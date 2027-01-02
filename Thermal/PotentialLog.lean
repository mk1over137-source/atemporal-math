/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PotentialDensity

@[expose] public section

/-!
# Abel sum of the chord logarithm as an integral
-/

open Real MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Poisson

variable {s : ℝ} {ρ : Circle → ℝ}

private theorem log_hasSum (hs : 0 < s) (x y : Circle) :
    HasSum (fun k : ℕ => ((↑(exp (-s)) * (x : ℂ) * conj (y : ℂ)) ^ (k+1) *
      ((k : ℂ) + 1)⁻¹).re) (-log ‖(y : ℂ) - exp (-s) * (x : ℂ)‖) := by
  let z := ↑(exp (-s)) * (x : ℂ) * conj (y : ℂ)
  have hz : ‖z‖ < 1 := (norm_mode s x y).trans_lt (radius_lt hs)
  have he : ‖1 - z‖ = ‖(y : ℂ) - exp (-s) * (x : ℂ)‖ := by
    rw [← one_mul ‖1 - z‖, ← Circle.norm_coe y, ← norm_mul, mul_sub, mul_one]
    rw [show (y : ℂ) * z = (↑(exp (-s)) * (x : ℂ)) * ((y : ℂ) * conj (y : ℂ)) by
      unfold z; ring]
    simp [Complex.mul_conj]
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hz)
  rwa [Complex.neg_re, Complex.log_re, he] at h

theorem V_integral (ν : Measure Circle) (hi : Integrable ρ ν) (hs : 0 < s) (x : Circle) :
    V (circleModes ν ρ) s x =
      ∫ y, ρ y * -log ‖(y : ℂ) - exp (-s) * (x : ℂ)‖ ∂ν := by
  rw [V, ite_eq_left hs, convolve ν hi hs x _ (fun k => ((k : ℂ) + 1)⁻¹) _ (log_hasSum hs x)]
  · refine tsum_congr fun k => ?_
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [radial_eq, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_natCast, mul_right_comm _ _ (_⁻¹), mul_inv_cancel₀ hk, one_mul]
  · intro k
    rw [norm_inv, inv_le_one_iff₀]
    right
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

end Thermal.Poisson
