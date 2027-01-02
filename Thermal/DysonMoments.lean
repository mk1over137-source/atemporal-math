/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.DysonGood
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

/-!
# Compact positive moments

Products of moment functions can be realised by independent factors. Equality
at every natural number implies equality at every nonnegative real exponent
by uniform polynomial approximation on a common compact interval.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Thermal.Dyson

/-- Moments of a finite positive measure on a bounded nonnegative interval. -/
def Moments (F : ℝ → ℝ) : Prop :=
  ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ) (B : ℝ), (∀ᵐ x ∂μ, x ∈ Icc 0 B) ∧
    ∀ s : ℝ, 0 ≤ s → F s = ∫ x, x ^ s ∂μ

variable {F G : ℝ → ℝ}

theorem Moments.of_map {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ᵐ x ∂μ, f x ∈ Icc 0 B)
    (h : ∀ s : ℝ, 0 ≤ s → F s = ∫ x, f x ^ s ∂μ) : Moments F := by
  refine ⟨μ.map f, inferInstance, B, (ae_map_iff hf.aemeasurable measurableSet_Icc).mpr hb, ?_⟩
  intro s hs
  rw [h s hs, integral_map hf.aemeasurable (continuous_rpow_const hs).aestronglyMeasurable]

theorem Moments.mul (hF : Moments F) (hG : Moments G) : Moments (fun s => F s * G s) := by
  obtain ⟨μ, hμ, B, hB, hF⟩ := hF
  obtain ⟨ν, hν, C, hC, hG⟩ := hG
  have hp : ∀ᵐ z ∂μ.prod ν, z.1 ∈ Icc 0 B ∧ z.2 ∈ Icc 0 C := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurable_fst measurableSet_Icc).inter (measurable_snd measurableSet_Icc))).mpr
    exact hB.mono fun _ hx => hC.mono fun _ hy => ⟨hx, hy⟩
  refine Moments.of_map (μ.prod ν) (fun z => z.1 * z.2) (measurable_fst.mul measurable_snd)
    (B := B * C) ?_ ?_
  · exact hp.mono fun _ h => ⟨mul_nonneg h.1.1 h.2.1, mul_le_mul h.1.2 h.2.2 h.2.1
      (h.1.1.trans h.1.2)⟩
  intro s hs
  rw [hF s hs, hG s hs, ← integral_prod_mul]
  exact integral_congr_ae (hp.mono fun _ h => (Real.mul_rpow h.1.1 h.2.1).symm)

theorem Moments.congr (hF : Moments F) (h : ∀ s, 0 ≤ s → F s = G s) : Moments G := by
  obtain ⟨μ, hμ, B, hB, hF⟩ := hF
  exact ⟨μ, hμ, B, hB, fun s hs => (h s hs).symm.trans (hF s hs)⟩

theorem moments_one : Moments (fun _ => 1) := by
  refine ⟨Measure.dirac 1, inferInstance, 1, (ae_dirac_iff measurableSet_Icc).mpr ?_, ?_⟩
  · exact ⟨zero_le_one, le_rfl⟩
  intro s _
  rw [integral_dirac, Real.one_rpow]

private theorem integrable_test {μ : Measure ℝ} [IsFiniteMeasure μ] {B : ℝ}
    (hb : ∀ᵐ x ∂μ, x ∈ Icc 0 B) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have h : IntegrableOn f (Icc 0 B) μ := hf.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hb] at h

private theorem polynomial_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B C : ℝ} (hb : ∀ᵐ x ∂μ, x ∈ Icc 0 B) (hc : ∀ᵐ x ∂ν, x ∈ Icc 0 C)
    (h : ∀ k : ℕ, (∫ x, x ^ k ∂μ) = ∫ x, x ^ k ∂ν) (p : _root_.Polynomial ℝ) :
    (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [_root_.Polynomial.eval_add]
    rw [integral_add (integrable_test hb p.continuous) (integrable_test hb q.continuous),
      integral_add (integrable_test hc p.continuous) (integrable_test hc q.continuous), hp, hq]
  | monomial k a =>
    simp_rw [_root_.Polynomial.eval_monomial, integral_const_mul, h]

private theorem moment_error {μ : Measure ℝ} [IsFiniteMeasure μ] {B : ℝ}
    (hb : ∀ᵐ x ∂μ, x ∈ Icc 0 B) {s ε : ℝ} (hs : 0 ≤ s) (p : _root_.Polynomial ℝ)
    (hp : ∀ x ∈ Icc 0 B, |p.eval x - x ^ s| < ε) :
    |(∫ x, p.eval x ∂μ) - ∫ x, x ^ s ∂μ| ≤ ε * μ.real univ := by
  rw [← integral_sub (integrable_test hb p.continuous)
    (integrable_test hb (continuous_rpow_const hs)), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (hb.mono fun x hx => (Real.norm_eq_abs _).le.trans (hp x hx).le)

/-- Use equality of integer moments only on bounded nonnegative supports. -/
theorem Moments.ext (hF : Moments F) (hG : Moments G) (h : ∀ k : ℕ, F k = G k)
    {s : ℝ} (hs : 0 ≤ s) : F s = G s := by
  obtain ⟨μ, hμ, B, hB, hF⟩ := hF
  obtain ⟨ν, hν, C, hC, hG⟩ := hG
  have hk (k : ℕ) : (∫ x, x ^ k ∂μ) = ∫ x, x ^ k ∂ν := by
    have e := h k
    rw [hF k (by positivity), hG k (by positivity)] at e
    simpa only [Real.rpow_natCast] using e
  by_contra hne
  let ε := |F s - G s| / (μ.real univ + ν.real univ + 1)
  have hp : 0 < μ.real univ + ν.real univ + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg measureReal_nonneg measureReal_nonneg) one_pos
  have he : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hp
  obtain ⟨p, hpoly⟩ := exists_polynomial_near_of_continuousOn 0 (max B C) (fun x => x ^ s)
    (continuous_rpow_const hs).continuousOn ε he
  have a := moment_error hB hs p (fun x hx => hpoly x (Icc_subset_Icc_right (le_max_left B C) hx))
  have b := moment_error hC hs p (fun x hx => hpoly x (Icc_subset_Icc_right (le_max_right B C) hx))
  rw [← hF s hs, abs_sub_comm] at a
  rw [← hG s hs, ← polynomial_moments hB hC hk p] at b
  have hle := (abs_sub_le (F s) (∫ x, p.eval x ∂μ) (G s)).trans (add_le_add a b)
  have heq : ε * (μ.real univ + ν.real univ + 1) = |F s - G s| := div_mul_cancel₀ _ hp.ne'
  linarith only [hle, heq, he]

/-- Weighted moments on the unit interval. Only the chosen representative
on the open interval enters the integral. -/
private theorem interval_moments (f w : ℝ → ℝ) (hf : Continuous f) (hw : Continuous w)
    (hb : ∀ x ∈ Ioo 0 1, f x ∈ Icc 0 1) (hp : ∀ x ∈ Ioo 0 1, 0 ≤ w x)
    (h : ∀ s : ℝ, 0 ≤ s → F s = ∫ x in Ioo 0 1, w x * f x ^ s) : Moments F := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hi : Integrable w μ :=
    (hw.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hm := hw.measurable.ennreal_ofReal
  let _ := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  refine Moments.of_map (μ.withDensity fun x => ENNReal.ofReal (w x)) f hf.measurable
    (B := 1) ?_ ?_
  · rw [ae_withDensity_iff hm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx _ => hb x hx
  intro s hs
  rw [h s hs, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [ENNReal.toReal_ofReal (hp x hx), smul_eq_mul]

private theorem beta_value {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ in Ioo 0 1, x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      Gamma a * Gamma b / Gamma (a + b) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    ← Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),
    Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

/-- Attach one beta factor using the random variable x(1-x)^i and the
unnormalised density (1-x)^(i-1). -/
theorem beta_factor (i : ℕ) (hi : 0 < i) :
    Moments (fun s => Gamma (s + 1) * Gamma ((i : ℝ) * (s + 1)) /
      Gamma (((i : ℝ) + 1) * (s + 1))) := by
  refine interval_moments (fun x => x * (1 - x) ^ i) (fun x => (1 - x) ^ (i - 1))
    (by fun_prop) (by fun_prop) ?_ ?_ ?_
  · intro x hx
    have h := sub_nonneg.mpr hx.2.le
    exact ⟨mul_nonneg hx.1.le (pow_nonneg h i), (mul_le_of_le_one_left
      (pow_nonneg h i) hx.2.le).trans (pow_le_one₀ h (sub_le_self 1 hx.1.le))⟩
  · exact fun _ hx => pow_nonneg (sub_nonneg.mpr hx.2.le) _
  intro s hs
  rw [show ((i : ℝ) + 1) * (s + 1) = s + 1 + i * (s + 1) by ring,
    ← beta_value (by positivity) (by positivity), add_sub_cancel_right]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h := sub_pos.mpr hx.2
  rw [Real.mul_rpow hx.1.le (pow_nonneg h.le i), ← Real.rpow_natCast_mul h.le,
    ← Real.rpow_natCast (1 - x) (i - 1), Nat.cast_sub hi, Nat.cast_one,
    show (i : ℝ) * (s + 1) - 1 = (i - 1) + i * s by ring, Real.rpow_add h]
  ring

private theorem power_factor (n i : ℕ) (hi : 0 < i) :
    Moments (fun s => ((n : ℝ) * s + i)⁻¹) := by
  refine interval_moments (fun x => x ^ n) (fun x => x ^ (i - 1)) (by fun_prop) (by fun_prop)
    (fun _ hx => ⟨pow_nonneg hx.1.le n, pow_le_one₀ hx.1.le hx.2.le⟩)
    (fun _ hx => pow_nonneg hx.1.le _) ?_
  intro s hs
  have hp : 0 < (n : ℝ) * s + i := by positivity
  have he : -1 < (n : ℝ) * s + i - 1 := by linarith
  calc
    _ = ∫ x : ℝ in 0..1, x ^ ((n : ℝ) * s + i - 1) := by
      rw [integral_rpow (Or.inl he), sub_add_cancel, one_rpow, Real.zero_rpow hp.ne',
        sub_zero, one_div]
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [← Real.rpow_natCast_mul hx.1.le, ← Real.rpow_natCast x (i - 1), Nat.cast_sub hi,
        Nat.cast_one, ← Real.rpow_add hx.1]
      congr 1
      ring

/-- Telescoping the beta factors yields the normalizing factor of a
symmetric Dirichlet integral without any simplex change of variables. -/
theorem dirichlet_factor (n : ℕ) (hn : 0 < n) :
    Moments (fun s => Gamma (s + 1) ^ n / Gamma ((n : ℝ) * (s + 1))) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine moments_one.congr fun s hs => ?_
    simp [div_self (Gamma_pos_of_pos (show 0 < s + 1 by positivity)).ne']
  | succ i hi ih =>
    refine (ih.mul (beta_factor i hi)).congr fun s hs => ?_
    have hpos := Gamma_pos_of_pos (show 0 < (i : ℝ) * (s + 1) by positivity)
    rw [Nat.cast_succ, pow_succ]
    field_simp

/-- The second chain gives the matching denominator without a Vandermonde
weight by using independent powers of the coordinate. -/
theorem power_chain (n i : ℕ) (hi : 0 < i) :
    Moments (fun s => Gamma ((n : ℝ) * s + 1) / Gamma ((n : ℝ) * s + i)) := by
  induction i, hi using Nat.le_induction with
  | base =>
    refine moments_one.congr fun s hs => ?_
    simp [div_self (Gamma_pos_of_pos (show 0 < (n : ℝ) * s + 1 by positivity)).ne']
  | succ i hi ih =>
    refine (ih.mul (power_factor n i hi)).congr fun s hs => ?_
    have hp : 0 < (n : ℝ) * s + i := by positivity
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one hp.ne', div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring

end Thermal.Dyson
