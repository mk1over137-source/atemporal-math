module

public import FccEstimates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! P03. Uniform bounds for the interaction and its first derivative. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Fcc

/-- Compare an absolutely continuous increment with an integrable inverse power.
The exponent and coefficient are chosen for both integrations in P03. -/
private theorem tailIncrement {f : ℝ → ℝ} {r b K : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hr : 0 < r) (hrb : r < b) (hf : AbsolutelyContinuousOnInterval f r b)
    (hd : ∀ᵐ x ∂volume.restrict (Ioc r b), |deriv f x| ≤ K * (x ^ (n + 1))⁻¹) :
    |f r - f b| ≤ K * (r ^ n)⁻¹ / n := by
  have hK : 0 ≤ K := by
    have hvol : volume (Ioc r b) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hrb)).ne'
    obtain ⟨x, hx, hdx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol hd
    have hx0 := hr.trans hx.1
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hdx) (by positivity)
  have hz : (0 : ℝ) ∉ uIcc r b := by
    rw [uIcc_of_le hrb.le]
    exact fun h => hr.not_ge h.1
  have hi := intervalIntegral.intervalIntegrable_zpow (μ := volume)
    (n := -((n + 1 : ℕ) : ℤ)) (Or.inr hz)
  have he : -((n + 1 : ℕ) : ℤ) ≠ -1 := by omega
  rw [abs_sub_comm, ← hf.integral_deriv_eq_sub, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hrb.le ?_ (hi.const_mul K)).trans ?_
  · simpa only [zpow_neg, zpow_natCast, Real.norm_eq_abs] using
      (ae_restrict_iff' measurableSet_Ioc).mp hd
  · rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨he, hz⟩),
      show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast]
    push_cast
    rw [show -((n : ℝ) + 1) + 1 = -(n : ℝ) by ring, div_neg, ← neg_div,
      neg_sub, ← mul_div_assoc]
    have hb := hr.trans hrb
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hK) (Nat.cast_nonneg n)

/-- A uniform bound on all changes of the derivative to the right of r controls
the derivative at r, since long secants have slope tending to zero. -/
private theorem tailSlope {f : ℝ → ℝ} {r K l : ℝ} (hl : Tendsto f atTop (𝓝 l))
    (h : ∀ b : ℝ, r < b → |deriv f r - deriv f b| ≤ K) : |deriv f r| ≤ K := by
  by_contra! hfail
  have hd (x : ℝ) (hx : r < x) : DifferentiableAt ℝ f x := by
    apply differentiableAt_of_deriv_ne_zero
    intro hz
    exact hfail.not_ge (by simpa only [hz, sub_zero] using h x hx)
  let a := r + 1
  have ha : r < a := lt_add_one _
  have hden : Tendsto (fun b : ℝ => b - a) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-a) tendsto_id
  have hs := ((hl.sub_const (f a)).div_atTop hden).abs.const_add K
  rw [abs_zero, add_zero] at hs
  apply hfail.not_ge
  apply ge_of_tendsto hs
  filter_upwards [eventually_gt_atTop a] with b hb
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hb
    (fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (ha.trans hx.1)).differentiableWithinAt)
  rw [← he]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (h c (ha.trans hc.1)))

/-- Integrating a constant almost-everywhere bound back from a fixed endpoint. -/
private theorem tailBackward {f : ℝ → ℝ} {a b B : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x ∂volume.restrict (Icc a b), |deriv f x| ≤ B)
    {r : ℝ} (hr : r ∈ Icc a b) : |f r| ≤ B * (b - r) + |f b| := by
  have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc hr.1 le_rfl
  have hac : AbsolutelyContinuousOnInterval f r b :=
    hf.mono (by rwa [uIcc_of_le hr.2, uIcc_of_le (hr.1.trans hr.2)])
  apply sub_le_iff_le_add.mp
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_sub_comm, ← hac.integral_deriv_eq_sub, ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr hr.2)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  rw [uIoc_of_le hr.2]
  simp only [Real.norm_eq_abs, ← ae_restrict_iff' measurableSet_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub) hd

/-- On the middle interval of length at most one, two backward estimates bound
both quantities by the same scale as the curvature and the data at the right endpoint. -/
private theorem tailMiddle {f : ℝ → ℝ} {a b B : ℝ} (hlen : b - a ≤ 1)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hf' : AbsolutelyContinuousOnInterval (deriv f) a b)
    (hd : ∀ᵐ x ∂volume.restrict (Icc a b), |deriv (deriv f) x| ≤ B)
    (hb : |f b| ≤ B) (hb' : |deriv f b| ≤ B)
    {r : ℝ} (hr : r ∈ Icc a b) : |f r| ≤ 3 * B ∧ |deriv f r| ≤ 2 * B := by
  have hB := (abs_nonneg _).trans hb
  have hprod (x : ℝ) (hx : x ∈ Icc a b) : B * (b - x) ≤ B :=
    mul_le_of_le_one_right hB ((sub_le_sub_left hx.1 b).trans hlen)
  have hbound (x : ℝ) (hx : x ∈ Icc a b) : |deriv f x| ≤ 2 * B := by
    linarith only [tailBackward hf' hd hx, hprod x hx, hb']
  have hder := (ae_restrict_iff' (μ := volume) measurableSet_Icc).mpr
    (Eventually.of_forall hbound)
  exact ⟨by linarith only [tailBackward hf hder hr, hprod r hr, hb], hbound r hr⟩

/-- Integrate the first derivative bound once more, using the normalization at infinity. -/
private theorem tailPotential {V : ℝ → ℝ} {r α : ℝ} (hr : 0 < r)
    (hac : ∀ b : ℝ, r < b → AbsolutelyContinuousOnInterval V r b)
    (hl : Tendsto V atTop (𝓝 0))
    (hd : ∀ x : ℝ, r < x → |deriv V x| ≤ α * (x ^ 9)⁻¹ / 9) :
    |V r| ≤ α * (r ^ 8)⁻¹ / 72 := by
  have hlim := (hl.const_sub (V r)).abs
  rw [sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop r] with b hb
  have hm : ∀ᵐ x ∂volume.restrict (Ioc r b), |deriv V x| ≤ α / 9 * (x ^ 9)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [div_mul_eq_mul_div]
    exact hd x hx.1
  have h := tailIncrement (n := 8) (by decide) hr hb (hac b hb) hm
  norm_num at h
  linarith only [h]

private theorem slopeAtInfinity {α q : ℝ} {V : ℝ → ℝ}
    (hd : ∀ r : ℝ, q ≤ r → |deriv V r| ≤ α * (r ^ 9)⁻¹ / 9) :
    Tendsto (deriv V) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ((eventually_ge_atTop q).mono fun r hr => hd r hr) ?_
  have h := (tendsto_pow_atTop (α := ℝ) (by decide : 9 ≠ 0)).inv_tendsto_atTop
  simpa using ((h.const_mul α).div_const 9)

/-- Uniform estimates with the absolute constant 12, valid for all admissible interactions. -/
theorem tailUniform (κ : ℝ) :
    ∀ α : ℝ, 0 < α → α < 1 / 10 →
    ∀ V : ℝ → ℝ, admissible κ α V →
      Tendsto (deriv V) atTop (𝓝 0) ∧
      (∀ r : ℝ, Real.sqrt (7 / 2) ≤ r →
        |deriv V r| ≤ α * (r ^ 9)⁻¹ / 9 ∧ |V r| ≤ α * (r ^ 8)⁻¹ / 72) ∧
      (∀ r ∈ Set.Icc (1 + α) (Real.sqrt (7 / 2)),
        |V r| + |deriv V r| ≤ 12 * α ^ ((1 : ℝ) / 4)) ∧
      V (Real.sqrt (8 / 3)) - 3 * V (Real.sqrt 3) ≤ 12 * α ^ ((1 : ℝ) / 4) := by
  rintro α hα hsmall V ⟨hc, hac, _, hl, _, _, hm, ht, _, _⟩
  let q := Real.sqrt (7 / 2)
  let B := α ^ ((1 : ℝ) / 4)
  have hq1 : 1 ≤ q := Real.one_le_sqrt.mpr (by norm_num)
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hs : Real.sqrt (8 / 3) ∈ Icc (1 + α) q :=
    ⟨(Real.le_sqrt (by positivity) (by norm_num)).mpr (by nlinarith),
     Real.sqrt_le_sqrt (by norm_num)⟩
  have h3 : Real.sqrt 3 ∈ Icc (1 + α) q :=
    ⟨hs.1.trans (Real.sqrt_le_sqrt (by norm_num)), Real.sqrt_le_sqrt (by norm_num)⟩
  have haq := hs.1.trans hs.2
  have hv (r b : ℝ) (hr : 0 < r) (hb : r ≤ b) : AbsolutelyContinuousOnInterval V r b :=
    ContDiffOn.absolutelyContinuousOnInterval (hc.mono (by
      rw [uIcc_of_le hb]
      exact fun _ hx => hr.le.trans hx.1))
  have hd (r : ℝ) (hr : q ≤ r) : |deriv V r| ≤ α * (r ^ 9)⁻¹ / 9 := by
    apply tailSlope hl
    intro b hb
    have hab := (haq.trans hr).trans hb.le
    have hdac : AbsolutelyContinuousOnInterval (deriv V) r b := (hac b hab).mono (by
      rw [uIcc_of_le hb.le, uIcc_of_le hab]
      exact Icc_subset_Icc (haq.trans hr) le_rfl)
    have h := tailIncrement (n := 9) (by decide) (hq0.trans_le hr) hb hdac
      (ae_restrict_of_ae_restrict_of_subset (fun _ hx => hr.trans hx.1.le) ht)
    simpa using h
  have hp {r : ℝ} (hr : q ≤ r) : |V r| ≤ α * (r ^ 8)⁻¹ / 72 :=
    tailPotential (hq0.trans_le hr) (fun b hb => hv r b (hq0.trans_le hr) hb.le)
      hl (fun x hx => hd x (hr.trans hx.le))
  have hB : α ≤ B := Real.self_le_rpow_of_le_one hα.le (by linarith) (by norm_num)
  have hpow (n : ℕ) : α * (q ^ n)⁻¹ ≤ α :=
    mul_le_of_le_one_right hα.le (inv_le_one_of_one_le₀ (one_le_pow₀ hq1))
  have hmid := @tailMiddle V (1 + α) q B
    (by linarith only [hα, show q ≤ 2 from Real.sqrt_le_iff.mpr (by norm_num)])
    (hv _ _ (by positivity) haq) (hac q haq) hm
    (by linarith only [hα, hp le_rfl, hpow 8, hB])
    (by linarith only [hα, hd q le_rfl, hpow 9, hB])
  refine ⟨slopeAtInfinity hd, fun r hr => ⟨hd r hr, hp hr⟩, ?_, ?_⟩
  · intro r hr
    linarith only [hα, hB, (hmid hr).1, (hmid hr).2]
  · linarith only [(le_abs_self _).trans (hmid hs).1, (neg_le_abs _).trans (hmid h3).1]

/-- P03 in the precise quantifier order used in the specification. -/
theorem tailProof : tailClaim :=
  fun κ _ => ⟨12, by norm_num, tailUniform κ⟩

end Fcc
