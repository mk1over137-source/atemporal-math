/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingNarrowCross

@[expose] public section

/-!
# A second-moment bound for a recut law
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

variable {ν : Measure Circle} {m : ℕ} {δ γ c L : ℝ} {w : Window m}
    {u : Circle → ℝ} {U : Set Circle}

private theorem narrow_kernel {a b : ℂ} {p z : Circle} {d : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h : ‖pole a b‖ ≤ 1 / 2) (hd : 0 < d)
    (hp : axisCost z ≤ dist z p ^ 2)
    (he : z ≠ p → poissonP a z ≤ 3 * d / dist z p ^ 2) :
    axisCost z * poissonP b z ≤ 12 * d := by
  refine (mul_le_mul_of_nonneg_right hp (poissonP_pos hb z).le).trans ?_
  by_cases hz : z = p
  · rw [hz, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    positivity
  have hh := (le_div_iff₀ (sq_pos_of_pos (dist_pos.mpr hz))).mp (he hz)
  have hf := mul_le_mul_of_nonneg_left (poisson_near_le ha hb h z) (sq_nonneg (dist z p))
  linarith only [hh, hf]

/-- Multiplying by the nearer squared chord cancels either fitted pole. -/
theorem Selected.axis_pool (h : Selected ν γ c L w) (hw : width w.x ≤ 1 / 2) (z : Circle) :
    axisCost z * w.σ z ≤ 12 * (2 * m + 1 : ℝ) * width w.x := by
  have hd : 0 < width w.x := exp_pos _
  have hs := south_interior hd (show width w.x ≤ 1 by linarith)
  have ha := narrow_kernel (by rw [norm_neg]; exact hs) h.ha h.left hd
    (show axisCost z ≤ dist z 1 ^ 2 from min_le_left _ _)
    (fun hz => (north_majorants hd hw hz).1)
  have hb := narrow_kernel hs h.hb h.right hd
    (show axisCost z ≤ dist z (-1) ^ 2 from min_le_right _ _)
    (fun hz => (south_majorants hd hw hz).1)
  rw [Window.σ, pool_eq]
  linarith only [ha, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m),
    mul_nonneg (Nat.cast_nonneg m) hd.le]

theorem axis_cap {z : Circle} (hz : z ∉ beltG δ) : axisCost z ≤ δ ^ 2 := by
  rw [beltG, mem_compl_iff, not_not, mem_union, Metric.mem_ball, Metric.mem_ball] at hz
  rcases hz with h | h
  · exact min_le_of_left_le (pow_le_pow_left₀ dist_nonneg h.le 2)
  exact min_le_of_right_le (pow_le_pow_left₀ dist_nonneg h.le 2)

private theorem density_bound (h : Selected ν γ c L w) (hw : width w.x ≤ 1 / 2)
    (hU : ∀ z ∉ U, w.ρ z ≤ 2 * w.σ z) {z : Circle} (hu : 0 ≤ u z)
    (hb : z ∈ beltG δ → u z = 0) (hd : u z ≤ 2 * w.ρ z) :
    axisCost z * u z ≤
      (beltG δ)ᶜ.indicator (fun _ => 48 * (2 * m + 1 : ℝ) * width w.x) z +
        2 * δ ^ 2 * U.indicator w.ρ z := by
  have hw' : 0 < width w.x := exp_pos _
  by_cases hz : z ∈ beltG δ
  · rw [hb hz, mul_zero, indicator_of_notMem (notMem_compl_iff.mpr hz), zero_add]
    exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => h.data.h0 _) _)
  rw [indicator_of_mem (mem_compl hz)]
  by_cases hs : z ∈ U
  · rw [indicator_of_mem hs]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    linarith only [mul_le_mul (axis_cap hz) hd hu (sq_nonneg δ)]
  rw [indicator_of_notMem hs, mul_zero, add_zero]
  have hh : u z ≤ 4 * w.σ z := by linarith only [hd, hU _ hs]
  linarith only [mul_le_mul_of_nonneg_left hh (axisCost_nonneg z), h.axis_pool hw z]

theorem narrow_axis [IsFiniteMeasure ν] (h : Selected ν γ c L w)
    (hw : width w.x ≤ 1 / 2) (hm : MeasurableSet U) (hU : ∀ z ∉ U, w.ρ z ≤ 2 * w.σ z)
    (du : Profile ν u) (hs : ∀ᵐ z ∂ν, z ∈ beltG δ → u z = 0)
    (hd : ∀ᵐ z ∂ν, u z ≤ 2 * w.ρ z) :
    axisMoment ν u ≤ 16 * capRemainder ν m δ * width w.x +
      2 * δ ^ 2 * ∫ z in U, w.ρ z ∂ν := by
  have h₁ := (integrable_const (μ := ν) (48 * (2 * m + 1 : ℝ) * width w.x)).indicator
    (measurable_beltG δ).compl
  have h₂ := ((h.data.density_integrable (Nat.succ_pos m)).indicator hm).const_mul (2 * δ ^ 2)
  refine (integral_mono_ae (axisCost_int du.mass) (h₁.add h₂) ?_).trans_eq ?_
  · filter_upwards [hs, hd] with z hz hh
    exact density_bound h hw hU (du.nn z) hz hh
  rw [integral_add' h₁ h₂, integral_const_mul, integral_indicator hm,
    integral_indicator (measurable_beltG δ).compl, setIntegral_const, smul_eq_mul, capRemainder]
  ring

end Thermal.Stability.Rate.Leading
