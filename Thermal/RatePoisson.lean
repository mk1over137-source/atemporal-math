/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSector
public import Thermal.EqualIntensity

@[expose] public section

/-!
# Exact two-pole profile, potential and energy

The first pole occurs once and the second m times. The formulas include
coincident poles and require no separation.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {a b : ℂ} {ν : Measure Circle}

/-- A full copy of the first Poisson probability and m copies of the second. -/
def pool (m : ℕ) (a b : ℂ) (z : Circle) : ℝ :=
  (K a z + m * K b z) / (2 * π)

theorem pool_continuous (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Continuous (pool m a b) :=
  ((K_continuous ha).add (continuous_const.mul (K_continuous hb))).div_const _

theorem pool_pos (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (z : Circle) :
    0 < pool m a b z :=
  div_pos (add_pos_of_pos_of_nonneg (K_pos ha z)
    (mul_nonneg (Nat.cast_nonneg _) (K_pos hb z).le)) two_pi_pos

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

include hν

theorem pool_mass (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (∫ z, pool m a b z ∂ν) = (m : ℝ) + 1 := by
  unfold pool
  rw [integral_div, integral_add (K_int ν ha) ((K_int ν hb).const_mul _),
    integral_const_mul, kernel_mass ν ha, kernel_mass ν hb, hν]
  exact (div_eq_iff two_pi_pos.ne').mpr (by ring)

theorem pool_potential (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (z : Circle) :
    circlePotential ν (pool m a b) z =
      -log ‖1 - a * (z : ℂ)‖ - m * log ‖1 - b * (z : ℂ)‖ := by
  let w : Fin (m + 1) → ℂ := Fin.cons a (fun _ => b)
  have hw (i : Fin (m + 1)) : ‖w i‖ < 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [w] using ha
    · simpa [w] using hb
  have e : pool m a b = Rational.profile w := by
    funext u
    simp [pool, Rational.profile, Fin.sum_univ_succ, w]
  rw [e, Rational.profile_potential ν hν hw]
  simp [Fin.sum_univ_succ, w, sub_eq_add_neg, add_comm]

omit hν in
private theorem kernel_log_int {c : ℂ} (hc : ‖c‖ < 1) (ha : ‖a‖ < 1) :
    Integrable (fun z : Circle => K c z * log ‖1 - a * (z : ℂ)‖) ν := by
  have he : Continuous (fun z : Circle => K c z * log ‖1 - a * (z : ℂ)‖) :=
    (K_continuous hc).mul (Continuous.log (by fun_prop)
      fun z => norm_ne_zero_iff.mpr (denominator ha (Circle.norm_coe z).le))
  exact he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem pool_log (m : ℕ) {c : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) :
    (∫ z, pool m a b z * log ‖1 - c * (z : ℂ)‖ ∂ν) =
      log ‖1 - c * conj a‖ + m * log ‖1 - c * conj b‖ := by
  unfold pool
  simp_rw [div_mul_eq_mul_div, add_mul, mul_assoc (m : ℝ)]
  rw [integral_div, integral_add (kernel_log_int ha hc) ((kernel_log_int hb hc).const_mul _),
    integral_const_mul, kernel_mean_log ν ha hc, kernel_mean_log ν hb hc, hν]
  exact (div_eq_iff two_pi_pos.ne').mpr (by ring)

omit hν in
private theorem pool_log_int (m : ℕ) {c : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hc : ‖c‖ < 1) : Integrable (fun z : Circle => pool m a b z * log ‖1 - c * (z : ℂ)‖) ν := by
  unfold pool
  simp_rw [div_mul_eq_mul_div, add_mul, mul_assoc (m : ℝ)]
  exact ((kernel_log_int ha hc).add ((kernel_log_int hb hc).const_mul _)).div_const _

/-- Full energy including both cross terms. -/
theorem pool_energy (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    pairing ν (pool m a b) (pool m a b) =
      -log (1 - ‖a‖ ^ 2) - (m : ℝ)^2 * log (1 - ‖b‖ ^ 2)
        - 2 * m * log ‖1 - a * conj b‖ := by
  have diag {c : ℂ} (hc : ‖c‖ < 1) : ‖1 - c * conj c‖ = 1 - ‖c‖ ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (numerator hc).le]
  have cross : ‖1 - b * conj a‖ = ‖1 - a * conj b‖ := by
    rw [← Complex.norm_conj (1 - b * conj a), map_sub, map_one, map_mul, starRingEnd_self_apply,
      mul_comm]
  unfold pairing
  simp_rw [pool_potential hν m ha hb, mul_sub, mul_neg, mul_left_comm _ (m : ℝ), ← neg_add']
  rw [integral_neg, integral_add (pool_log_int m ha hb ha) ((pool_log_int m ha hb hb).const_mul _),
    integral_const_mul, pool_log hν m ha hb ha, pool_log hν m ha hb hb,
    diag ha, diag hb, cross]
  ring

end Thermal.Stability.Rate
