/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeTail
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Expect

/-! # Mixed laws of uniformly sampled finite experiments

Sample a parameter from an arbitrary probability law, then use a
uniform finite random choice. This directly models random vertices
followed by a uniform permutation, without a conditional density.
-/

open MeasureTheory ProbabilityTheory
open scoped Real BigOperators

namespace LatticeLimit

noncomputable section

variable {Ω X : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace X]
  {μ : ProbabilityMeasure X} {D : X → Ω → ℤ}

/-- Integer law of one uniform finite experiment. -/
def finiteLaw (v : Ω → ℤ) : ProbabilityMeasure ℤ :=
  let _ : MeasurableSpace Ω := ⊤
  (uniformOn (Set.univ : Set Ω)).toProbabilityMeasure.map v

/-- The integer law from drawing a parameter and independently choosing
one index of its finite experiment. -/
def mixed (μ : ProbabilityMeasure X) (D : X → Ω → ℤ) : ProbabilityMeasure ℤ :=
  let _ : MeasurableSpace Ω := ⊤
  ((μ : Measure X).prod (uniformOn (Set.univ : Set Ω))).toProbabilityMeasure.map
    (Function.uncurry D)

variable {E : Type*} [NormedAddCommGroup E]

section
variable [NormedSpace ℝ E]

private theorem finite_integral (v : Ω → ℤ) (g : ℤ → E) :
    let _ : MeasurableSpace Ω := ⊤
    (∫ k, g k ∂(finiteLaw v : Measure ℤ)) =
      ∫ i, g (v i) ∂uniformOn (Set.univ : Set Ω) := by
  let _ : MeasurableSpace Ω := ⊤
  exact integral_map (measurable_of_countable v).aemeasurable
    (continuous_of_discreteTopology (f := g)).aestronglyMeasurable

theorem finiteLaw.integral [CompleteSpace E] (v : Ω → ℤ) (g : ℤ → E) :
    (∫ k, g k ∂(finiteLaw v : Measure ℤ)) = (Fintype.card Ω : ℝ)⁻¹ • ∑ i, g (v i) := by
  let _ : MeasurableSpace Ω := ⊤
  rw [finite_integral,integral_fintype Integrable.of_finite,Finset.smul_sum]
  simp [measureReal_def,uniformOn_univ]

/-- Fubini gives the exact average of the conditional integrals and
integrability of that average. -/
theorem mixed.integral (hD : ∀ i, Measurable fun x => D x i)
    {g : ℤ → E} (hg : Integrable g (mixed μ D : Measure ℤ)) :
    Integrable (fun x => ∫ k, g k ∂(finiteLaw (D x) : Measure ℤ)) (μ : Measure X) ∧
    (∫ k, g k ∂(mixed μ D : Measure ℤ)) =
      ∫ x, ∫ k, g k ∂(finiteLaw (D x) : Measure ℤ) ∂(μ : Measure X) := by
  let _ : MeasurableSpace Ω := ⊤
  have hv : Measurable (Function.uncurry D) := measurable_from_prod_countable_left hD
  have hi : Integrable (g ∘ Function.uncurry D)
      ((μ : Measure X).prod (uniformOn (Set.univ : Set Ω))) :=
    (integrable_map_measure (continuous_of_discreteTopology (f := g)).aestronglyMeasurable hv.aemeasurable).mp hg
  simp only [finite_integral]
  refine ⟨hi.integral_prod_left,?_⟩
  exact (integral_map hv.aemeasurable (continuous_of_discreteTopology (f := g)).aestronglyMeasurable).trans
    (integral_prod _ hi)

end

/-- A common bound on the first absolute moments of the finite laws is
enough to prove integrability for the joint experiment. -/
theorem mixed.integrable (hD : ∀ i, Measurable fun x => D x i)
    {g : ℤ → E} {B : ℝ}
    (hb : ∀ᵐ x ∂(μ : Measure X), (∫ k, ‖g k‖ ∂(finiteLaw (D x) : Measure ℤ)) ≤ B) :
    Integrable g (mixed μ D : Measure ℤ) := by
  let _ : MeasurableSpace Ω := ⊤
  have hv : Measurable (Function.uncurry D) := measurable_from_prod_countable_left hD
  let ν := (μ : Measure X).prod (uniformOn (Set.univ : Set Ω))
  have hg : AEStronglyMeasurable (g ∘ Function.uncurry D) ν :=
    ((continuous_of_discreteTopology (f := g)).stronglyMeasurable.comp_measurable hv).aestronglyMeasurable
  apply (integrable_map_measure (continuous_of_discreteTopology (f := g)).aestronglyMeasurable hv.aemeasurable).mpr
  refine (integrable_prod_iff hg).mpr ⟨.of_forall fun _ => Integrable.of_finite,?_⟩
  refine (integrable_const B).mono' hg.norm.integral_prod_right' ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  rwa [finite_integral] at hx

end
end LatticeLimit
