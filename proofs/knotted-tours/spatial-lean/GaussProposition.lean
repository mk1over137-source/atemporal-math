/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import GaussMotion
import GaussBridge

/-! # Finite bounds on diagram equivalence classes

The moves here are exactly the generators of GaussFormula.Related.
The resulting estimate concerns classes of signed arrow diagrams. No
identification with ambient-isotopy classes is used.
-/

open Equiv Finset CassonGauss EightTrials FiniteAtoms MixedWalsh LinkParity PlaneNull

namespace GaussFormula

open scoped Classical

variable {n : ℕ}

/-- Fraction of tours whose based diagram lies in the specified class. -/
noncomputable def classMass (p : Fin n → Fin n → List Step)
    (d : List (Arrow (TourTime n))) : ℝ :=
  (#{ω : Perm (Fin n) | Related (diagram p ω) d} : ℝ) / Fintype.card (Perm (Fin n))

theorem class_le_mass (p : Fin n → Fin n → List Step) (d : List (Arrow (TourTime n))) :
    classMass p d ≤ mass (fun ω => (gauss p ω : ℝ)) (value d) := by
  unfold classMass mass FiniteAtoms.hits
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hω
  have eq := invariant (mem_filter.mp hω).2
  rw [value_diagram] at eq
  exact mem_filter.mpr ⟨mem_univ _,by simp only [eq]⟩

private theorem point_le_sup {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (u : ℤ) :
    mass f u ≤ pStar f := by
  apply le_ciSup _ u
  refine ⟨1,?_⟩
  rintro _ ⟨i,rfl⟩
  change mass f (i : ℝ) ≤ 1
  rw [mass,div_le_iff₀ (by positivity),one_mul,FiniteAtoms.hits]
  exact_mod_cast card_le_univ _

/-- Both finite estimates and the strict complement bound for each
equivalence class of diagrams. -/
def ClassEstimates (p : Fin n → Fin n → List Step) : Prop :=
  ∀ d, tail (n/8) / 16 ≤ 1 - classMass p d ∧
    classMass p d ^ 2 ≤ 1032696 / (5 * n) ∧
    (16 ≤ n → 1/840 < 1 - classMass p d)

theorem class_estimates {p : Fin n → Fin n → List Step}
    (h : Estimates (fun ω => (gauss p ω : ℝ))) : ClassEstimates p := by
  intro d
  have hm := class_le_mass p d
  have hs := hm.trans (point_le_sup _ _)
  have hn : 0 ≤ classMass p d := by
    unfold classMass
    positivity
  exact ⟨h.1.trans (sub_le_sub_left hs _),(pow_le_pow_left₀ hn hs 2).trans h.2.1,
    fun hn' => (h.2.2 hn' _).trans_le (sub_le_sub_left hm _)⟩

/-- Direct count of tours outside a fixed diagram class. -/
theorem away_from_diagram {p : Fin n → Fin n → List Step}
    (h : ClassEstimates p) (hn : 16 ≤ n) (d : List (Arrow (TourTime n))) :
    1/840 < (#{ω : Perm (Fin n) | ¬Related (diagram p ω) d} : ℝ) /
      Fintype.card (Perm (Fin n)) := by
  apply lt_of_lt_of_eq ((h d).2.2 hn)
  rw [classMass,sub_eq_iff_eq_add,← add_div,eq_div_iff (by positivity),one_mul,add_comm]
  exact_mod_cast (card_univ.symm.trans
    (card_filter_add_card_filter_not (fun ω : Perm (Fin n) => Related (diagram p ω) d)).symm)

/-- Transfer the estimates to the quadratic coefficient for any Conway
system on a family containing every tour diagram. -/
def CoefficientEstimates (p : Fin n → Fin n → List Step) : Prop :=
  ∀ {S : List (Arrow (TourTime n)) → Prop}
    {K : List (Arrow (TourTime n)) → Polynomial ℤ}
    {L : Arrow (TourTime n) → List (Arrow (TourTime n)) → Polynomial ℤ},
    Conway S K L → (∀ ω, S (diagram p ω)) →
      Estimates (fun ω => ((K (diagram p ω)).coeff 2 : ℝ))

theorem coefficient_estimates {p : Fin n → Fin n → List Step}
    (h : Estimates (fun ω => (gauss p ω : ℝ))) : CoefficientEstimates p := by
  intro S K L hc hs
  simpa only [tour_coeff hc p _ (hs _)] using h

/-- Finite estimates for projected spatial tours. The diagram-class
bounds require no skein hypotheses. The coefficient statement quantifies
over normalized Conway systems admitting the projected diagrams. -/
theorem spatial_proposition (hn : 0 < n) (v : Fin n → Point) (g : Finset (Fin n) → List Side)
    (hv : Function.Injective v)
    (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j))
    (hd : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
      Disjoint e.image f.image) :
    ∃ F J p, Realizes v g F J ∧
      Travels (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render) J p ∧
      ClassEstimates p ∧ CoefficientEstimates p ∧
      (16 ≤ n → ∀ d, 1/840 < (#{ω : Perm (Fin n) | ¬Related (diagram p ω) d} : ℝ) /
        Fintype.card (Perm (Fin n))) := by
  obtain ⟨F,J,p,hF,hp',he⟩ := spatial_estimates hn v g hv hp hd
  have hc := class_estimates he
  exact ⟨F,J,p,hF,hp',hc,coefficient_estimates he,away_from_diagram hc⟩

end GaussFormula
