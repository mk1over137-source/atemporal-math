/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapSplit

@[expose] public section

/-!
# Moving one label to the opposite group
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

variable {m : ℕ} {a : ℂ} {γ : ℝ}

/-- Scalar cost paid by the misplaced label. -/
def price (a : ℂ) (γ : ℝ) : ℝ :=
  (1 - ‖a‖) ^ (2 * γ) * adjust a ^ (2 * γ)

/-- Profile assigned to the distinguished coordinate, including its Poisson density. -/
def first (m : ℕ) (a : ℂ) (γ : ℝ) (z : Circle) : ℝ :=
  poissonP a z * (pool m a (-a) z / poissonP a z) ^ (1 - γ)

/-- Profile multiplier for a remaining coordinate. -/
def rest (m : ℕ) (a : ℂ) (γ : ℝ) (z : Circle) : ℝ :=
  (pool m a (-a) z / (m * poissonP (-a) z)) ^ (1 - γ)

private theorem exchange {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (γ : ℝ) :
    r * (1 + c / r) ^ (1 - γ) =
      c ^ (1 - γ) * r ^ γ * (1 + c⁻¹ * r) ^ (1 - γ) := by
  have he : 1 + c / r = c / r * (1 + c⁻¹ * r) := by field_simp; ring
  rw [he, Real.mul_rpow (div_pos hc hr).le (by positivity), Real.div_rpow hc.le hr.le,
    Real.rpow_sub hr, Real.rpow_one]
  have h := rpow_pos_of_pos hr γ
  field_simp

theorem pull_first_heavy (ha : ‖a‖ < 1) (hm : 0 < m) (γ : ℝ) (y : Circle) :
    K a y * first m a γ (move a y) =
      (2 * π)⁻¹ * (m : ℝ) ^ (1 - γ) * price a γ * factor a (m : ℝ)⁻¹ γ y := by
  have hp := poissonP_pos ha (move a y)
  have hq := poissonP_pos (opposite ha) (move a y)
  have hr : pool m a (-a) (move a y) / poissonP a (move a y) =
      1 + (m : ℝ) / leakage a y := by
    rw [pool_eq, leakage]
    field_simp
  have he : K a y * poissonP a (move a y) = (2 * π)⁻¹ * leakage a y := by
    rw [← pull_poisson ha y, leakage]
    field_simp
  rw [first, hr, ← mul_assoc, he, mul_assoc, exchange (leakage_pos ha y)
    (Nat.cast_pos.mpr hm), leakage_power ha, price, factor, correction]
  ring

theorem pull_rest_heavy (ha : ‖a‖ < 1) (hm : 0 < m) (γ : ℝ) (y : Circle) :
    rest m a γ (move a y) = correction a (m : ℝ)⁻¹ γ y := by
  have hq := poissonP_pos (opposite ha) (move a y)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [rest, correction, pool_eq, leakage]
  congr 1
  field_simp
  ring

theorem pull_first_light (ha : ‖a‖ < 1) (m : ℕ) (γ : ℝ) (y : Circle) :
    K (-a) y * first m a γ (move (-a) y) = (2 * π)⁻¹ * correction (-a) m γ y := by
  have hp := poissonP_pos ha (move (-a) y)
  have hr : pool m a (-a) (move (-a) y) / poissonP a (move (-a) y) =
      1 + (m : ℝ) * leakage (-a) y := by
    rw [pool_eq, leakage, neg_neg]
    field_simp
  have he := pull_poisson (opposite ha) y
  rw [neg_neg] at he
  rw [first, hr, ← mul_assoc, he, correction]

theorem pull_rest_light (ha : ‖a‖ < 1) (hm : 0 < m) (γ : ℝ) (y : Circle) :
    K (-a) y * K (-a) (move (-a) y) * rest m a γ (move (-a) y) =
      (m : ℝ) ^ (γ - 1) * price a γ * factor (-a) m γ y := by
  have hp := poissonP_pos ha (move (-a) y)
  have hq := poissonP_pos (opposite ha) (move (-a) y)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr : pool m a (-a) (move (-a) y) / (m * poissonP (-a) (move (-a) y)) =
      1 + (m : ℝ)⁻¹ / leakage (-a) y := by
    rw [pool_eq, leakage, neg_neg]
    field_simp
    ring
  have he : K (-a) y * K (-a) (move (-a) y) = leakage (-a) y := by
    have hk := kernel_cancel (opposite ha) y
    rw [neg_neg] at hk
    have hc := K_pos ha (move (-a) y)
    rw [leakage, neg_neg, poissonP, poissonP, mul_div_mul_left _ _ (inv_ne_zero two_pi_pos.ne')]
    rw [eq_div_iff hc.ne', mul_right_comm, hk, one_mul]
  rw [he, rest, hr, exchange (leakage_pos (opposite ha) y) (inv_pos.mpr hm'), inv_inv,
    Real.inv_rpow hm'.le, ← Real.rpow_neg hm'.le, neg_sub, leakage_power (opposite ha),
    norm_neg, price, factor, correction, show adjust (-a) = adjust a by simp [adjust]]
  ring

end Thermal.Stability.Rate.Leading.Cap
