/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import SharpStatement
import GaussProposition

/-! # Uniform atom bounds for projected tours of spatial graphs

The diagram relation uses the moves in GaussFormula. The assertion about
the polynomial coefficient quantifies over normalized Conway systems. -/

namespace SharpTour
open Equiv Finset EightTrials ExchangeMinor CassonGauss GaussFormula LinkParity PlaneNull
open FiniteAtoms (mass)
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {E : ℝ}

/-- The order statistic on the crossing table of the projected paths
recovers the full integer two-arrow count. -/
theorem path_statistic {v : Fin n → Vertex} {g : Finset (Fin n) → List Piece}
    {J : Fin n → Fin n → Eval} {p : Fin n → Fin n → List Step}
    (hp : Travels v g J p) (ω : Perm (Fin n)) :
    tourSum (pathCross J) (tie p) ω = (gauss p ω : ℝ) := by
  rw [tourSum,gauss,Int.cast_sum]
  refine Eq.trans ?_ (sum_subset (filter_subset (fun i : Tuple n => Monotone i) univ) ?_)
  · refine sum_congr rfl fun i _ => ?_
    rw [score]
    split
    · next hi => rw [tie_strict hp hi,Int.cast_mul]
    rfl
  intro i hu hi
  have hn : ¬ Monotone i := fun h => hi (mem_filter.mpr ⟨hu,h⟩)
  rw [tie_nonmono hn,Int.cast_zero]

theorem path_upper (h : Upper E) (hn : 0 < n)
    {v : Fin n → Vertex} {g : Finset (Fin n) → List Piece}
    {J : Fin n → Fin n → Eval} {p : Fin n → Fin n → List Step}
    (hp : Travels v g J p) (hr : Reciprocal (pathCross J))
    (hw : Witnesses (pathCross J)) (u : ℝ) :
    mass (fun ω => (gauss p ω : ℝ)) u ≤ E / (n:ℝ)^2 := by
  have he := h hn hr hw (tie p) (fun ω => ⟨gauss p ω,path_statistic hp ω⟩) u
  simp only [path_statistic hp,expect_eq_sum_div_card,card_univ,sum_boole] at he
  exact he

/-- One constant controls the integer two-arrow count, every signed
diagram class and the second coefficient of every admissible system. -/
structure PathBounds (E : ℝ) (p : Fin n → Fin n → List Step) : Prop where
  /-- The unconditional atom estimate. -/
  atoms : ∀ u, mass (fun ω => (gauss p ω : ℝ)) u ≤ E / (n:ℝ)^2
  /-- Uniformity in the target of the equivalence relation. -/
  classes : ∀ d, classMass p d ≤ E / (n:ℝ)^2
  /-- Coefficient estimate for a system admitting all tour diagrams. -/
  coefficient : ∀ {S : List (Arrow (TourTime n)) → Prop}
    {K : List (Arrow (TourTime n)) → Polynomial ℤ}
    {L : Arrow (TourTime n) → List (Arrow (TourTime n)) → Polynomial ℤ},
    Conway S K L → (∀ ω, S (diagram p ω)) →
      ∀ u, mass (fun ω => ((K (diagram p ω)).coeff 2 : ℝ)) u ≤ E / (n:ℝ)^2

theorem path_bounds {p : Fin n → Fin n → List Step}
    (h : ∀ u, mass (fun ω => (gauss p ω : ℝ)) u ≤ E / (n:ℝ)^2) :
    PathBounds E p := by
  refine ⟨h,fun d => (class_le_mass p d).trans (h _),?_⟩
  intro S K L hc hs u
  simpa only [tour_coeff hc p _ (hs _)] using h u

/-- One projection and one choice of oriented paths serve simultaneously
for every tour, value and target diagram. -/
theorem spatial_upper (h : Upper E) (hn : 0 < n)
    (v : Fin n → Point) (g : Finset (Fin n) → List Side)
    (hv : Function.Injective v)
    (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j))
    (hd : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
      Disjoint e.image f.image) :
    ∃ F J p, Realizes v g F J ∧
      Travels (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render) J p ∧
      PathBounds E p := by
  obtain ⟨F,J,_,_,_,hf,hD,hS,hR⟩ := spatial_input v g hv hp hd
  obtain ⟨p,ht⟩ := travels_exists hf.oriented
  exact ⟨F,J,p,hf,ht,path_bounds (path_upper h hn ht hR (witnesses hD hS))⟩

end
end SharpTour
