/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBalanced

@[expose] public section

/-!
# The beta integral for the two-profile surplus

Set p = 1/(2γ), with 1/2 < p < 1. The substitution x = (t/(1−t))^p
makes both endpoint cancellations visible in one exact derivative.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {p t : ℝ}

/-- The scaled surplus in a bounded coordinate. -/
def integrand (p t : ℝ) : ℝ :=
  (1 - t ^ (2 * p) - (1 - t) ^ (2 * p)) / (t * (1 - t)) *
    (t * (1 - t)) ^ (-p)

private def betaKernel (p t : ℝ) : ℝ := (t * (1 - t)) ^ (-p)

private def boundary (p t : ℝ) : ℝ :=
  (2 * t - 1 + (1 - t) ^ (2 * p) - t ^ (2 * p)) * betaKernel p t

/-- The real specialization of the complex beta integral, as in
Thermal.DysonMoments, with the two endpoint powers combined. -/
private theorem beta_mass (hp : p < 1) :
    (∫ t in Ioo (0 : ℝ) 1, betaKernel p t) = Gamma (1 - p) ^ 2 / Gamma (2 * (1 - p)) := by
  have h := sub_pos.mpr hp
  apply Complex.ofReal_injective
  rw [sq, two_mul, Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_add,
    ← Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),
    Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [betaKernel, Real.mul_rpow hx.1.le (sub_nonneg.mpr hx.2.le),
    Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rw [sub_right_comm (1 : ℂ), sub_self, zero_sub]

private theorem power_bounds (hp : 1 / 2 < p) (hp' : p < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    t ^ 2 ≤ t ^ (2 * p) ∧ t ^ (2 * p) ≤ t := by
  refine ⟨?_, Real.rpow_le_self_of_le_one ht.1 ht.2 (by linarith)⟩
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp ht.1 ht.2 (by linarith) (by norm_num)

private theorem beta_int (hp : p < 1) :
    IntegrableOn (betaKernel p) (Ioo (0 : ℝ) 1) := by
  have h := Gamma_pos_of_pos (sub_pos.mpr hp)
  have h' := Gamma_pos_of_pos (mul_pos two_pos (sub_pos.mpr hp))
  exact Integrable.of_integral_ne_zero ((beta_mass hp).trans_ne (by positivity))

private theorem integrand_int (hp : 1 / 2 < p) (hp' : p < 1) :
    IntegrableOn (integrand p) (Ioo (0 : ℝ) 1) := by
  have hm : Measurable (integrand p) := by unfold integrand; fun_prop
  refine ((beta_int hp').const_mul 2).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
  have h := sub_pos.mpr ht.2
  obtain ⟨h₁,h₂⟩ := power_bounds hp hp' (Ioo_subset_Icc_self ht)
  obtain ⟨h₃,h₄⟩ := power_bounds hp hp' (show 1-t ∈ Icc (0:ℝ) 1 from
    ⟨h.le, sub_le_self _ ht.1.le⟩)
  have h₅ := mul_pos ht.1 h
  rw [Real.norm_eq_abs, integrand, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h₅ _)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h₅.le _)
  rw [abs_div, abs_of_pos h₅, div_le_iff₀ h₅]
  exact abs_le.mpr ⟨by linarith [h₅], by linarith⟩

private theorem boundary_bound (hp : 1 / 2 < p) (hp' : p < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |boundary p t| ≤ (t * (1 - t)) ^ (1 - p) := by
  have hv := sub_nonneg.mpr ht.2
  have hb := mul_nonneg ht.1 hv
  obtain ⟨h₁,h₂⟩ := power_bounds hp hp' ht
  obtain ⟨h₃,h₄⟩ := power_bounds hp hp' (show 1-t ∈ Icc (0:ℝ) 1 from
    ⟨hv, sub_le_self _ ht.1⟩)
  rw [boundary, betaKernel, abs_mul, abs_of_nonneg (Real.rpow_nonneg hb _)]
  have h : |2 * t - 1 + (1 - t) ^ (2 * p) - t ^ (2 * p)| ≤ t * (1 - t) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hb (-p))).trans_eq ?_
  rcases hb.eq_or_lt with h | h
  · rw [← h, zero_mul, Real.zero_rpow (sub_pos.mpr hp').ne']
  rw [sub_eq_add_neg 1 p, Real.rpow_add h, Real.rpow_one]

private theorem boundary_continuous (hp : 1 / 2 < p) (hp' : p < 1) :
    ContinuousOn (boundary p) (Icc 0 1) := by
  intro t ht
  rcases (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)).eq_or_lt with hb | hb
  · have he := boundary_bound hp hp' ht
    rw [← hb, Real.zero_rpow (sub_pos.mpr hp').ne'] at he
    have h : ContinuousAt (fun y : ℝ => (y * (1 - y)) ^ (1 - p)) t := by
      fun_prop (disch := first | right; linarith | positivity)
    have h' := h.continuousWithinAt (s := Icc 0 1)
    rw [ContinuousWithinAt, ← hb, Real.zero_rpow (sub_pos.mpr hp').ne'] at h'
    rw [ContinuousWithinAt, abs_nonpos_iff.mp he]
    have hl := h'.neg
    rw [neg_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h'
      (eventually_mem_nhdsWithin.mono fun _ hy => (abs_le.mp (boundary_bound hp hp' hy)).1)
      (eventually_mem_nhdsWithin.mono fun _ hy => (abs_le.mp (boundary_bound hp hp' hy)).2)
  apply ContinuousAt.continuousWithinAt
  unfold boundary betaKernel
  fun_prop (disch := first | exact Or.inl hb.ne' | right; linarith | positivity)

private theorem boundary_deriv (p : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (boundary p)
      (p * integrand p t - (4 * p - 2) * betaKernel p t) t := by
  have hx := ht.1
  have hv := sub_pos.mpr ht.2
  have hb := mul_pos hx hv
  have hd := hasDerivAt_id' t
  have he := hd.const_sub 1
  have h₁ := hd.rpow_const (p := 2 * p) (Or.inl hx.ne')
  have h₂ := he.rpow_const (p := 2 * p) (Or.inl hv.ne')
  have h₃ := (hd.mul he).rpow_const (p := -p) (Or.inl hb.ne')
  have h := ((((hd.const_mul 2).sub_const 1).add h₂).sub h₁).mul h₃
  unfold boundary betaKernel integrand
  convert h using 1
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hv.ne', Real.rpow_sub_one hb.ne']
  field_simp
  ring

/-- Evaluation of the transformed integral. The derivative has zero
integral since its primitive vanishes at both endpoints. -/
theorem integrand_mass (hp : 1 / 2 < p) (hp' : p < 1) :
    (∫ t in Ioo (0 : ℝ) 1, p * integrand p t) =
      (4 * p - 2) * (Gamma (1 - p) ^ 2 / Gamma (2 * (1 - p))) := by
  have hi := (integrand_int hp hp').const_mul p
  have hj := (beta_int hp').const_mul (4 * p - 2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (boundary_continuous hp hp') (fun _ ht => boundary_deriv p ht)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hi.sub hj))
  have h₀ : boundary p 0 = 0 := abs_nonpos_iff.mp (by
    simpa [Real.zero_rpow (sub_pos.mpr hp').ne'] using boundary_bound hp hp' (left_mem_Icc.mpr zero_le_one))
  have h₁ : boundary p 1 = 0 := abs_nonpos_iff.mp (by
    simpa [Real.zero_rpow (sub_pos.mpr hp').ne'] using boundary_bound hp hp' (right_mem_Icc.mpr zero_le_one))
  rw [h₀, h₁, sub_zero, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub hi hj, sub_eq_zero] at h
  rw [h, integral_const_mul, beta_mass hp']

end Thermal.Stability.Rate.Leading.Belt
