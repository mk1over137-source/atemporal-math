/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialMarginal

@[expose] public section

/-!
# Exact tangent errors for intensity and interaction
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius
open scoped ComplexConjugate

variable {ν : Measure Circle} {ρ σ : Circle → ℝ} {L : ℝ}

private theorem integral_test_difference {f : Circle → ℝ}
    (hr : Integrable ρ ν) (hs : Integrable σ ν)
    (hr' : Integrable (fun z => ρ z * f z) ν) (hs' : Integrable (fun z => σ z * f z) ν)
    (hf : ∀ z, |f z| ≤ L) :
    |(∫ z, ρ z * f z ∂ν) - (∫ z, σ z * f z ∂ν)| ≤ (∫ z, |ρ z - σ z| ∂ν) * L := by
  rw [← integral_sub hr' hs', ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hr.sub' hs).abs.mul_const _) (ae_of_all _ fun z => ?_)
  rw [← sub_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)

/-- No assumption on the masses or their normalization is needed in the tangent identity. -/
theorem marginal_test_diff (n : ℕ) (d : Profile ν ρ) (e : Profile ν σ)
    (r : LogReference ν ρ σ) (hl : ∀ z, |log (σ z)| ≤ L) :
    |marginal ν n ρ - marginal ν n σ - relative ν ρ σ| ≤
      (∫ z, |ρ z - σ z| ∂ν) * L := by
  rw [marginal, marginal, (relative_eq d.nn (ae_of_all _ r.support) d.ent r.cross).2,
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
  exact integral_test_difference d.mass e.mass r.cross e.ent hl

/-- The exact remainder is a nonnegative signed energy. -/
theorem interaction_test_diff [ν.IsHaarMeasure] (d : Profile ν ρ) (e : Profile ν σ)
    (hl : ∀ z, |circlePotential ν σ z| ≤ L) :
    |pairing ν ρ ρ - pairing ν σ σ - differenceEnergy ν ρ σ| ≤
      (∫ z, |ρ z - σ z| ∂ν) * (2 * L) := by
  have h := integral_test_difference d.mass e.mass
    (d.pair_integrable e) (e.pair_integrable e) hl
  rw [differenceEnergy, show pairing ν ρ ρ - pairing ν σ σ -
      (pairing ν ρ ρ + pairing ν σ σ - 2 * pairing ν ρ σ) =
      2 * (pairing ν ρ σ - pairing ν σ σ) by ring, abs_mul, abs_of_pos two_pos,
      mul_left_comm _ (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left h two_pos.le

variable {a b : ℂ} {x : ℝ}

private theorem kernel_log_interval (ha : ‖a‖ < 1)
    (hw : width x ^ 2 / 16384 ≤ 1 - ‖a‖ ^ 2) (z : Circle) :
    |log (K a z)| ≤ x + log 65536 := by
  have hd := log_le_log (pole_denom ha z) ((pole_denom_upper a z).trans
    (show 1 + ‖a‖ ≤ 2 by linarith only [ha]))
  have hl := width_log_lower (by norm_num) hw
  have ht : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  have hh : log 65536 = log 16384 + log 4 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  apply abs_le.mpr
  constructor
  · rw [log_K ha]
    linarith only [hl, hd, hh, ht]
  linarith only [kernel_log_upper ha z, hl, hh]

/-- Loss for the linear entropy test at logarithmic width x. -/
def logPoolCost (m : ℕ) (x : ℝ) : ℝ :=
  x + log 65536 + log (m + 1 : ℝ) + |log (2 * π)|

/-- Both components have controlled logs after centring, even at equal masses. -/
theorem centred_pool_log {m : ℕ} (hm : 0 < m) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hc : ‖a + m * b‖ ≤ (m + 1 : ℝ) / 4 + 1 / 8)
    (ht : width x ^ 2 / 64 ≤ separation a b) (z : Circle) :
    |log (pool m a b z)| ≤ logPoolCost m x := by
  have hs := (centred_sizes hm ha hc).1
  obtain ⟨hl, hr⟩ := product_controls_widths ha hb (width_product hs ht)
  obtain ⟨h₁, h₂⟩ := abs_le.mp (kernel_log_interval ha hl z)
  have h₃ := (abs_le.mp (kernel_log_interval hb hr z)).2
  have h₄ := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg m) : (1 : ℝ) ≤ m + 1)
  have hp := K_pos ha z
  have hq := mul_nonneg (Nat.cast_nonneg m) (K_pos hb z).le
  have hu : K a z + m * K b z ≤ (m + 1 : ℝ) * exp (x + log 65536) := by
    linarith only [(log_le_iff_le_exp hp).mp h₂, mul_le_mul_of_nonneg_left
      ((log_le_iff_le_exp (K_pos hb z)).mp h₃) (Nat.cast_nonneg m)]
  have hh := log_le_log (add_pos_of_pos_of_nonneg hp hq) hu
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hh
  rw [pool, log_div (by positivity) two_pi_pos.ne', logPoolCost]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  exact abs_le.mpr ⟨by linarith only [h₁, h₄, log_le_log hp (le_add_of_nonneg_right hq)],
    by linarith only [hh]⟩

theorem pool_first [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (∫ z, pool m a b z • (z : ℂ) ∂ν) = conj (a + m * b) := by
  have h₁ := scaled_first hν ha 1
  simp only [Nat.cast_one, one_mul] at h₁
  have ha' := profile_continuous ν (poissonP_continuous ha) fun z => (poissonP_pos ha z).le
  have hb' : Profile ν (fun z => m * poissonP b z) :=
    profile_continuous ν (continuous_const.mul (poissonP_continuous hb))
      (fun z => mul_nonneg (Nat.cast_nonneg m) (poissonP_pos hb z).le)
  simp_rw [pool_eq, add_smul]
  rw [integral_add ha'.first_int hb'.first_int, h₁, scaled_first hν hb,
    map_add, map_mul, map_natCast]

end Thermal.Stability.Rate.Leading
