/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Formalization assisted by Codex (OpenAI), 23 December 2026.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Differentiating the partition function

The reference measure is the unperturbed joint law. The logarithmic derivative
is the expectation of the sum of the coordinate scores under the tilted law.
The hypotheses isolate local domination and the two one-variable derivatives.
-/

open Set Filter Topology MeasureTheory

namespace Thermal

variable {X : Type*} {n : ℕ}

/-- Joint tilt before normalization, written in logarithmic form. -/
noncomputable def tilt (γ : ℝ) (V p : ℝ → X → ℝ) (s : ℝ) (x : Fin n → X) : ℝ :=
  Real.exp (∑ i, (2 * γ * V s (x i) + (1 - γ) * Real.log (p s (x i))))

/-- Logarithmic derivative in terms of two one-variable derivatives. -/
noncomputable def score (γ : ℝ) (V' p p' : ℝ → X → ℝ) (s : ℝ) (x : Fin n → X) : ℝ :=
  ∑ i, (2 * γ * V' s (x i) + (1 - γ) * (p' s (x i) / p s (x i)))

variable {γ s : ℝ} {V V' p p' : ℝ → X → ℝ}

/-- Agreement with the product in (6) for positive input. -/
theorem tilt_eq_prod (γ : ℝ) (V : ℝ → X → ℝ) (hp : ∀ y, 0 < p s y) (x : Fin n → X) :
    tilt γ V p s x = ∏ i, Real.exp (2 * γ * V s (x i)) * (p s (x i)) ^ (1 - γ) := by
  rw [tilt, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_add, Real.rpow_def_of_pos (hp _), mul_comm (1 - γ)]

/-- The derivative of a finite product, evaluated before integration. -/
theorem hasDerivAt_tilt (γ : ℝ) (hV : ∀ y, HasDerivAt (fun u => V u y) (V' s y) s)
    (hp : ∀ y, HasDerivAt (fun u => p u y) (p' s y) s)
    (hpos : ∀ y, 0 < p s y) (x : Fin n → X) :
    HasDerivAt (fun u => tilt γ V p u x)
      (tilt γ V p s x * score γ V' p p' s x) s := by
  unfold tilt score
  apply HasDerivAt.exp
  refine HasDerivAt.fun_sum (A := fun i u =>
    2 * γ * V u (x i) + (1 - γ) * Real.log (p u (x i))) ?_
  intro i _
  exact ((hV (x i)).const_mul _).fun_add (((hp (x i)).log (hpos _).ne').const_mul _)

variable [MeasurableSpace X]

/-- The partition function relative to the reference joint measure. -/
noncomputable def partition (μ : Measure (Fin n → X)) (γ : ℝ) (V p : ℝ → X → ℝ)
    (s : ℝ) : ℝ :=
  ∫ x, tilt γ V p s x ∂μ

/-- Mean score under the normalized tilt. -/
noncomputable def logPartitionRate (μ : Measure (Fin n → X)) (γ : ℝ)
    (V V' p p' : ℝ → X → ℝ) (s : ℝ) : ℝ :=
  ∫ x, (tilt γ V p s x / partition μ γ V p s) * score γ V' p p' s x ∂μ

/-- Local analytic hypotheses at a positive time. The nonzero mass also
excludes Lean's default value for the integral of a nonintegrable tilt. -/
structure TiltRegular (μ : Measure (Fin n → X)) (γ : ℝ)
    (V V' p p' : ℝ → X → ℝ) (s : ℝ) : Prop where
  mass : partition μ γ V p s ≠ 0
  measurable : ∀ᶠ u in 𝓝 s, AEStronglyMeasurable (tilt γ V p u) μ
  measurableDeriv : AEStronglyMeasurable
    (fun x => tilt γ V p s x * score γ V' p p' s x) μ
  localData : ∃ (U : Set ℝ) (b : (Fin n → X) → ℝ), U ∈ 𝓝 s ∧ Integrable b μ ∧
    (∀ᵐ x ∂μ, ∀ u ∈ U, ‖tilt γ V p u x * score γ V' p p' u x‖ ≤ b x) ∧
    (∀ u ∈ U, ∀ y, 0 < p u y) ∧
    (∀ u ∈ U, ∀ y, HasDerivAt (fun r => V r y) (V' u y) u) ∧
    (∀ u ∈ U, ∀ y, HasDerivAt (fun r => p r y) (p' u y) u)

/-- Derivative of log partition under the normalized tilted law. -/
theorem TiltRegular.hasDerivAt {μ : Measure (Fin n → X)}
    (h : TiltRegular μ γ V V' p p' s) :
    HasDerivAt (fun u => Real.log (partition μ γ V p u)) (logPartitionRate μ γ V V' p p' s) s := by
  obtain ⟨U, b, hU, hb, hdom, hpos, hV, hp⟩ := h.localData
  have hi : Integrable (tilt γ V p s) μ := by
    by_contra he
    exact h.mass (integral_undef he)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := tilt γ V p) (F' := fun u x => tilt γ V p u x * score γ V' p p' u x)
    hU h.measurable hi h.measurableDeriv hdom hb (ae_of_all _ fun x u hu =>
      hasDerivAt_tilt γ (hV u hu) (hp u hu) (hpos u hu) x)).2
  refine (hd.log h.mass).congr_deriv ?_
  unfold logPartitionRate partition
  simp_rw [div_mul_eq_mul_div, integral_div]

end Thermal
