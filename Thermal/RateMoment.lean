/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBudget

@[expose] public section

/-!
# Entropy of a piece dominated by a Poisson kernel

The kernel is the disk Jacobian, with integral equal to the total Haar
mass. Its centre in circle coordinates is the conjugate of its parameter.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {a b : ℂ} {ν : Measure Circle}

private theorem mean_re (ν : Measure Circle) [ν.IsHaarMeasure] (ha : ‖a‖ < 1)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball 0 1)) :
    (∫ z, K a z * (f z).re ∂ν) = ν.real Set.univ * (f (conj a)).re := by
  have hc : Continuous (fun z : Circle => K a z • f z) := by
    apply (K_continuous ha).smul
    refine hf.continuousOn.comp_continuous continuous_subtypeVal (fun z => ?_)
    rw [closure_ball _ one_ne_zero]
    simp [Metric.mem_closedBall]
  have hi := hc.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hr : (∫ z, (K a z • f z).re ∂ν) = (∫ z, K a z • f z ∂ν).re := integral_re hi
  rw [Mobius.formula ν ha hf] at hr
  simpa only [Complex.smul_re, smul_eq_mul] using hr

theorem kernel_mass (ν : Measure Circle) [ν.IsHaarMeasure] (ha : ‖a‖ < 1) :
    (∫ z, K a z ∂ν) = ν.real Set.univ := by
  simpa using mean_re ν ha (f := fun _ => 1) (differentiable_const _).diffContOnCl

private theorem analytic_log (hb : ‖b‖ < 1) :
    DiffContOnCl ℂ (fun z : ℂ => Complex.log (1 - b * z)) (Metric.ball 0 1) := by
  have hs (z : ℂ) (hz : z ∈ closure (Metric.ball (0 : ℂ) 1)) :
      1 - b * z ∈ Complex.slitPlane := by
    rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right] at hz
    rw [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.one_re]
    refine Or.inl (sub_pos.mpr ((Complex.re_le_norm _).trans_lt ?_))
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg b) hz).trans_lt hb
  have hd : Differentiable ℂ (fun z : ℂ => 1 - b * z) := by fun_prop
  exact ⟨hd.differentiableOn.clog (fun z hz => hs z (subset_closure hz)),
    hd.continuous.continuousOn.clog hs⟩

/-- The mean of the log denominator, with independent interior parameters. -/
theorem kernel_mean_log (ν : Measure Circle) [ν.IsHaarMeasure]
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (∫ z, K a z * log ‖1 - b * (z : ℂ)‖ ∂ν) =
      ν.real Set.univ * log ‖1 - b * conj a‖ := by
  simpa only [Complex.log_re] using mean_re ν ha (analytic_log hb)

/-- Exact entropy of the unnormalized disk Jacobian. -/
theorem kernel_entropy (ν : Measure Circle) [ν.IsHaarMeasure] (ha : ‖a‖ < 1) :
    (∫ z, K a z * log (K a z) ∂ν) = ν.real Set.univ * (-log (1 - ‖a‖ ^ 2)) := by
  have hm := kernel_mean_log ν ha ha
  have he : ‖1 - a * conj a‖ = 1 - ‖a‖ ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (numerator ha).le]
  rw [he] at hm
  have hc : Continuous (fun z : Circle => K a z * log ‖1 - a * (z : ℂ)‖) :=
    (K_continuous ha).mul (Continuous.log (by fun_prop)
      fun z => norm_ne_zero_iff.mpr (denominator ha (Circle.norm_coe z).le))
  have hi := hc.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hpoint (z : Circle) : K a z * log (K a z) =
      K a z * log (1 - ‖a‖ ^ 2) - 2 * (K a z * log ‖1 - a * (z : ℂ)‖) := by
    rw [log_K ha]
    ring
  simp_rw [hpoint]
  rw [integral_sub ((K_int ν ha).mul_const _) (hi.const_mul _),
    integral_mul_const, integral_const_mul, kernel_mass ν ha, hm]
  ring

/-- A one-sided bound uniform in the disk parameter, including the pole. -/
theorem kernel_log_upper (ha : ‖a‖ < 1) (z : Circle) :
    log (K a z) ≤ -log (1 - ‖a‖ ^ 2) + log 4 := by
  have hd : 0 < ‖1 - a * (z : ℂ)‖ := norm_pos_iff.mpr (denominator ha (Circle.norm_coe z).le)
  have he := norm_sub_norm_le (1 : ℂ) (a * (z : ℂ))
  rw [norm_one, norm_mul, Circle.norm_coe, mul_one] at he
  have hp : 1 - ‖a‖ ^ 2 ≤ 2 * ‖1 - a * (z : ℂ)‖ := by
    nlinarith only [he, sq_nonneg (1 - ‖a‖)]
  have hh : K a z * (1 - ‖a‖ ^ 2) ≤ 4 := by
    rw [K, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hd)]
    nlinarith only [pow_le_pow_left₀ (numerator ha).le hp 2]
  have h := Real.log_le_log (mul_pos (K_pos ha z) (numerator ha)) hh
  rw [log_mul (K_pos ha z).ne' (numerator ha).ne'] at h
  linarith only [h]

/-- For a dominated subdensity the loss is bounded by the missing mass
times log 4. Equality of the two masses removes the error completely. -/
theorem kernel_piece [ν.IsHaarMeasure] (ha : ‖a‖ < 1) {C : ℝ} {f : Circle → ℝ}
    (hi : Integrable f ν) (h : ∀ᵐ z ∂ν, f z ≤ C * K a z) :
    (∫ z, f z ∂ν) * (-log (1 - ‖a‖ ^ 2)) -
      (C * ν.real Set.univ - ∫ z, f z ∂ν) * log 4 ≤ ∫ z, f z * log (K a z) ∂ν := by
  let L := -log (1 - ‖a‖ ^ 2) + log 4
  have hm : ∀ᵐ z ∂ν, f z * L - f z * log (K a z) ≤
      C * (K a z * L - K a z * log (K a z)) := by
    filter_upwards [h] with z hz
    rw [← mul_sub, ← mul_sub, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr (kernel_log_upper ha z))
  have hk := K_int ν ha
  have h₁ := (hi.mul_const L).sub (log_K_integrable ha hi)
  have h₂ := ((hk.mul_const L).sub (log_K_integrable ha hk)).const_mul C
  have ht := integral_mono_ae h₁ h₂ hm
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (hi.mul_const _) (log_K_integrable ha hi), integral_mul_const,
    integral_const_mul, integral_sub (hk.mul_const _) (log_K_integrable ha hk),
    integral_mul_const, kernel_mass ν ha, kernel_entropy ν ha] at ht
  unfold L at ht
  linarith only [ht]

end Thermal.Stability.Rate
