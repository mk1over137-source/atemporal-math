/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeMixEvents
import PlaneNull

/-! # Uniform reordering of exchangeable vertices

The product law is a special case. Exchangeability here is invariance
of the joint law under every finite relabelling. No assumptions on
the conditional law given the unlabelled set are needed.
-/

open MeasureTheory ProbabilityTheory
open scoped Real BigOperators

namespace LatticeLimit

noncomputable section

variable {ι X : Type*} [MeasurableSpace X]

/-- Finite exchangeability, stated on the joint law of all vertices. -/
def Exchangeable (μ : ProbabilityMeasure (ι → X)) : Prop :=
  ∀ σ : Equiv.Perm ι, MeasurePreserving (fun x => x ∘ σ)
    (μ : Measure (ι → X)) (μ : Measure (ι → X))

variable [Fintype ι]

/-- The joint distribution of independent points with a common law. -/
def vertexLaw (ι : Type*) [Fintype ι] (ν : ProbabilityMeasure X) :
    ProbabilityMeasure (ι → X) :=
  (Measure.pi (fun _ : ι => (ν : Measure X))).toProbabilityMeasure

theorem vertexLaw.exchangeable (ν : ProbabilityMeasure X) :
    Exchangeable (vertexLaw ι ν) :=
  fun σ => InfiniteRank.select (ν : Measure X) σ σ.injective

variable [DecidableEq ι] {μ : ProbabilityMeasure (ι → X)} {A : (ι → X) → ℤ}

/-- The conditional law on all labelled tours of a fixed vertex list. -/
def tourLaw (A : (ι → X) → ℤ) (x : ι → X) : ProbabilityMeasure ℤ :=
  finiteLaw (fun σ : Equiv.Perm ι => A (x ∘ σ))

omit [MeasurableSpace X] in
theorem tourLaw.atom_count (A : (ι → X) → ℤ) (x : ι → X) (k : ℤ) :
    atom (tourLaw A x) k =
      ((Finset.univ.filter (fun σ : Equiv.Perm ι => A (x ∘ σ) = k)).card : ℝ) /
        (Fintype.card ι).factorial := by
  rw [tourLaw,finiteLaw.atom_count,Fintype.card_perm]

/-- Random reordering does not change any measurable statistic in law. -/
theorem Exchangeable.law (he : Exchangeable μ) (hA : Measurable A) :
    μ.map A = mixed μ (fun x (σ : Equiv.Perm ι) => A (x ∘ σ)) := by
  let _ : MeasurableSpace (Equiv.Perm ι) := ⊤
  let g (p : (ι → X) × Equiv.Perm ι) := A (p.1 ∘ p.2)
  have hg : Measurable g :=
    measurable_from_prod_countable_left fun σ => hA.comp (he σ).measurable
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro s hs
  change ((μ : Measure (ι → X)).map A) s =
    (((μ : Measure (ι → X)).prod
      (uniformOn (Set.univ : Set (Equiv.Perm ι)))).map g) s
  rw [Measure.map_apply hA hs,Measure.map_apply hg hs,Measure.prod_apply_symm (hg hs)]
  symm
  refine (lintegral_congr (g := fun _ => (μ : Measure (ι → X)) (A ⁻¹' s)) ?_).trans ?_
  · intro σ
    exact (he σ).measure_preimage (hA hs).nullMeasurableSet
  simp

variable {T a c C K L U n : ℝ} {k : ℤ}

theorem Exchangeable.decay (he : Exchangeable μ) (hA : Measurable A)
    (hd : ∀ᵐ x ∂(μ : Measure (ι → X)), Decay (tourLaw A x) T a c C) :
    Decay (μ.map A) T a c C := by
  rw [he.law hA]
  exact mixed.decay (fun σ => hA.comp (he σ).measurable) hd

theorem Exchangeable.high (he : Exchangeable μ) (hA : Measurable A)
    (hh : ∀ᵐ x ∂(μ : Measure (ι → X)), High (tourLaw A x) T K) :
    High (μ.map A) T K := by
  rw [he.law hA]
  exact mixed.high (fun σ => hA.comp (he σ).measurable) hh

theorem Exchangeable.atom_le (he : Exchangeable μ) (hA : Measurable A)
    (h : ∀ᵐ x ∂(μ : Measure (ι → X)), T * atom (tourLaw A x) k ≤ U) :
    T * atom (μ.map A) k ≤ U := by
  rw [he.law hA]
  exact mixed.atom_le (fun σ => hA.comp (he σ).measurable) h

theorem Exchangeable.le_atom (he : Exchangeable μ) (hA : Measurable A)
    (h : ∀ᵐ x ∂(μ : Measure (ι → X)), L ≤ T * atom (tourLaw A x) k) :
    L ≤ T * atom (μ.map A) k := by
  rw [he.law hA]
  exact mixed.le_atom (fun σ => hA.comp (he σ).measurable) h

theorem Exchangeable.smoothed (he : Exchangeable μ) (hA : Measurable A)
    (h : ∀ᵐ x ∂(μ : Measure (ι → X)), Smoothed (tourLaw A x) n c C) :
    Smoothed (μ.map A) n c C := by
  rw [he.law hA]
  exact mixed.smoothed (fun σ => hA.comp (he σ).measurable) h

end
end LatticeLimit
