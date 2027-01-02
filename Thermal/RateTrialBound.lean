/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateProfile

@[expose] public section

/-!
# Two lower bounds for the same trial weight

The distinguished coordinate can take its reference density from the
group. This gives the extra contribution when it is near that group.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {m : ℕ} {a b : ℂ} {γ : ℝ} {x : Fin (m + 1) → Circle}

theorem pool_eq (m : ℕ) (a b : ℂ) (z : Circle) :
    pool m a b z = poissonP a z + m * poissonP b z := by
  unfold pool poissonP
  ring

theorem groupRatio_one_le (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hg : γ ≤ 1)
    (y : Fin m → Circle) : 1 ≤ groupRatio m b γ (pool m a b) y := by
  apply Finset.one_le_prod₀
  intro j _
  have hp : 0 < m * poissonP b (y j) :=
    mul_pos (Nat.cast_pos.mpr (Fin.pos j)) (poissonP_pos hb _)
  apply one_le_rpow _ (sub_nonneg.mpr hg)
  rw [le_div_iff₀ hp, one_mul, pool_eq]
  exact le_add_of_nonneg_left (poissonP_pos ha _).le

theorem density_power {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (γ : ℝ) :
    p * (r / p) ^ (1 - γ) = p ^ γ * r ^ (1 - γ) := by
  rw [div_rpow hr hp.le, ← mul_div_assoc, div_eq_iff (rpow_pos_of_pos hp _).ne',
    mul_right_comm (p ^ γ), ← rpow_add hp, add_sub_cancel, rpow_one]

variable {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

include hν

theorem weight_lower (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (m + 1))
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hx : Function.Injective x) {r : ℝ}
    (hr : 0 ≤ r) (hl : r ≤ pool m a b (x i)) :
    branchCoeff m γ * joint i a hb γ x * crossProduct i a b γ x *
        (r / poissonP a (x i)) ^ (1 - γ) ≤
      weight ν γ (pool m a b) (pool m a b) x := by
  rw [weight_factor hν ha hb i hγ hx (fun _ => pool_pos m ha hb _)]
  have hp := poissonP_pos ha (x i)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    (mul_nonneg (branchCoeff_pos m γ).le (joint_nonneg i ha hb γ x)) (crossProduct_pos ha hb i γ hx).le)
  have h := rpow_le_rpow (div_nonneg hr hp.le)
    (div_le_div_of_nonneg_right hl hp.le) (sub_nonneg.mpr hg)
  exact h.trans (le_mul_of_one_le_right (rpow_nonneg
    (div_nonneg (hr.trans hl) hp.le) _) (groupRatio_one_le ha hb hg _))

theorem weight_first (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (m + 1))
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hx : Function.Injective x) :
    branchCoeff m γ * joint i a hb γ x * crossProduct i a b γ x ≤
      weight ν γ (pool m a b) (pool m a b) x := by
  have hp := poissonP_pos ha (x i)
  have hl : poissonP a (x i) ≤ pool m a b (x i) := by
    rw [pool_eq]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (poissonP_pos hb _).le)
  simpa only [div_self hp.ne', one_rpow, mul_one] using weight_lower hν ha hb i hγ hg hx hp.le hl

theorem weight_other (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (m + 1))
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hx : Function.Injective x) :
    branchCoeff m γ * (poissonP a (x i) ^ γ * (m * poissonP b (x i)) ^ (1 - γ)) *
        ensembleAt m γ hb (others i x) * crossProduct i a b γ x ≤
      weight ν γ (pool m a b) (pool m a b) x := by
  have hr : 0 ≤ m * poissonP b (x i) := mul_nonneg (Nat.cast_nonneg _) (poissonP_pos hb _).le
  have hl : m * poissonP b (x i) ≤ pool m a b (x i) := by
    rw [pool_eq]
    exact le_add_of_nonneg_left (poissonP_pos ha _).le
  rw [← density_power (poissonP_pos ha _) hr]
  apply le_trans _ (weight_lower hν ha hb i hγ hg hx hr hl)
  unfold joint
  exact le_of_eq (by ring)

end Thermal.Stability.Rate
