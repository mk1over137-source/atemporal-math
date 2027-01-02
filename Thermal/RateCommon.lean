/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMaximal

@[expose] public section

/-!
# Cost of the wrong-side majorant

All dependence on the shape of the error passes through its mass.
No bound on its entropy is needed.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [IsFiniteMeasure ν] {b : ℂ} {d w : ℝ} {e : Circle → ℝ}

/-- Total-mass bound for the normalized remainder. -/
def remainderCost (K : ℝ) := 2 * π * (1 + K) + 1

theorem missMajorant_int (γ K d w : ℝ) (hb : ‖b‖ < 1) (hi : Integrable e ν) :
    Integrable (missMajorant γ K d w b e) ν :=
  (((poissonPower_int hb (1 - γ)).const_mul _).add
    ((remainder_int K (d + w) hi).const_mul _)).const_mul _

theorem missMajorant_integral (hν : ν.real Set.univ = 2 * π) (γ : ℝ) {K : ℝ}
    (hk : 0 ≤ K) (hd : 0 < d) (hw : 0 ≤ w) (hb : ‖b‖ < 1)
    (hi : Integrable e ν) (he : (∫ z, e z ∂ν) ≤ w) :
    (∫ z, missMajorant γ K d w b e z ∂ν) ≤
      K ^ γ * (K ^ (1 - γ) * poleMass ν d γ b +
        d ^ γ * (d + w) ^ (1 - γ) * remainderCost K) := by
  have hp := poissonPower_int (ν := ν) hb (1 - γ)
  have hr := remainder_int K (d + w) hi
  unfold missMajorant
  rw [integral_const_mul, integral_add (hp.const_mul _) (hr.const_mul _),
    integral_const_mul, integral_const_mul, mul_rpow hk hd.le]
  have h : (∫ z, remainder K (d + w) e z ∂ν) ≤ remainderCost K :=
    remainder_mass hν K hd hw hi he
  unfold poleMass
  rw [mul_assoc (K ^ γ), mul_add (d ^ γ), mul_left_comm (d ^ γ), ← mul_assoc (d ^ γ)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (by positivity))) (by positivity)

end Thermal.Stability.Rate
