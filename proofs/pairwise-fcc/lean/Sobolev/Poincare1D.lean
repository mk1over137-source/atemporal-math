/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# One-dimensional Poincaré inequalities (Conti–Zwicknagl, Lemma 5.6)

* `weighted_poincare_1d`, `weighted_poincare_1d_div`, `weighted_poincare_1d_mirror`: Lemma 5.6.
* `lintegral_pt_poincare_1d`, `poincare_1d_mean`: plain Poincaré on an interval.
* `lintegral_sub_average_le`: from an arbitrary constant to the mean (finite measures).

All integrals are `lintegral`s (`ℝ≥0∞`-valued), so no integrability hypotheses are needed.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance
of the author.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Sobolev

/-- FTC bound: for a `C¹` function on `Ioo a b` and `Icc x y ⊆ Ioo a b`, the increment is bounded by
the `L¹`-norm of the derivative on `Ioc x y`. -/
lemma enorm_sub_le_lintegral_Ioc {φ : ℝ → ℝ} {a b x y : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo a b))
    (hxy : x ≤ y) (hsub : Icc x y ⊆ Ioo a b) :
    ‖φ y - φ x‖ₑ ≤ ∫⁻ t in Ioc x y, ‖deriv φ t‖ₑ := by
  have hdiff : ∀ t ∈ Ioo a b, HasDerivAt φ (deriv φ t) t := fun t ht =>
    ((hφ.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hcont : ContinuousOn (deriv φ) (Ioo a b) :=
    hφ.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hint : IntervalIntegrable (deriv φ) volume x y :=
    (hcont.mono (by simpa [uIcc_of_le hxy] using hsub)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hdiff t (hsub (by simpa [uIcc_of_le hxy] using ht))) hint
  rw [← hftc, intervalIntegral.integral_of_le hxy]
  exact eNorm_integral_le_lintegral_eNorm _

/-- FTC bound: the oscillation of a `C¹` function on an interval is bounded by the `L¹`-norm of
the derivative. -/
lemma enorm_sub_le_lintegral_deriv {φ : ℝ → ℝ} {a b : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo a b))
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    ‖φ x - φ y‖ₑ ≤ ∫⁻ t in Ioo a b, ‖deriv φ t‖ₑ := by
  wlog hxy : x ≤ y generalizing x y
  · rw [← eNorm_neg, neg_sub]; exact this hy hx (not_le.1 hxy).le
  have hsub : Icc x y ⊆ Ioo a b := fun t ht => ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
  rw [← eNorm_neg, neg_sub]
  exact (enorm_sub_le_lintegral_Ioc hφ hxy hsub).trans
    (lintegral_mono_set fun t ht => ⟨lt_of_lt_of_le hx.1 ht.1.le, lt_of_le_of_lt ht.2 hy.2⟩)

/-- Jensen/Hölder in `ℝ≥0∞`: `(∫ g)^p ≤ μ(univ)^{p-1} ∫ g^p`. -/
lemma lintegral_rpow_le_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ} (hp : 1 ≤ p)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ x, g x ∂μ) ^ p ≤ μ univ ^ (p - 1) * ∫⁻ x, g x ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hq : (p / (p - 1)).HolderConjugate p := by
    constructor
    · field_simp; ring
    · exact div_pos (by linarith) (by linarith)
    · linarith
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq (f := fun _ => (1 : ℝ≥0∞)) (g := g)
    aemeasurable_const hg
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 := ENNReal.rpow_le_rpow h (by linarith : (0:ℝ) ≤ p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
  have e1 : 1 / (p / (p - 1)) * p = p - 1 := by field_simp
  have e2 : 1 / p * p = 1 := by field_simp
  rw [e1, e2, ENNReal.rpow_one] at h2
  exact h2


/-- From a constant to the mean: if `∫ ‖f - c‖^p ≤ M` for some constant `c` (finite measure), then
`∫ ‖f - ⨍ f‖^p ≤ 2^p M`. -/
lemma lintegral_sub_average_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {c : ℝ} {M : ℝ≥0∞}
    (h : ∫⁻ x, ‖f x - c‖ₑ ^ p ∂μ ≤ M) :
    ∫⁻ x, ‖f x - ⨍ y, f y ∂μ‖ₑ ^ p ∂μ ≤ 2 ^ p * M := by
  have hp0 : 0 < p := by linarith
  by_cases hM : M = ∞
  · simp [hM, ENNReal.mul_top]
  by_cases hμ : μ univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 hμ
    simp [this]
  have hμ0 : 0 < μ.real univ := ENNReal.toReal_pos hμ (measure_ne_top _ _)
  have hg : AEMeasurable (fun x => ‖f x - c‖ₑ) μ := (hf.sub aestronglyMeasurable_const).eNorm
  set D := ∫⁻ x, ‖f x - c‖ₑ ∂μ with hD
  have hD1 : D ^ p ≤ μ univ ^ (p - 1) * M :=
    (lintegral_rpow_le_mul μ hp hg).trans (by gcongr)
  have hDfin : D ≠ ∞ := by
    intro hDt
    rw [hDt, ENNReal.top_rpow_of_pos hp0] at hD1
    have : μ univ ^ (p - 1) * M ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top _ _)) hM
    exact this (top_le_iff.1 hD1)
  have hint : Integrable (fun x => f x - c) μ :=
    ⟨hf.sub aestronglyMeasurable_const, by rw [HasFiniteIntegral]; exact lt_top_iff_ne_top.2 hDfin⟩
  have hfint : Integrable f μ := by
    convert hint.add (integrable_const c) using 1; ext x; simp
  set m := ⨍ y, f y ∂μ with hm
  have hmeq : ∫ x, f x ∂μ = μ.real univ * m := by
    rw [hm, average_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hμ0.ne', one_mul]
  have hI : ∫ x, (f x - c) ∂μ = μ.real univ * (m - c) := by
    rw [integral_sub hfint (integrable_const c), hmeq]; simp; ring
  have h1 : ENNReal.ofReal (μ.real univ) * ‖m - c‖ₑ ≤ D := by
    have := eNorm_integral_le_lintegral_eNorm (μ := μ) (fun x => f x - c)
    rw [hI, eNorm_mul] at this
    rwa [Real.eNorm_eq_ofReal hμ0.le] at this
  have hμr : ENNReal.ofReal (μ.real univ) = μ univ := by
    simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hμr] at h1
  have h2 : μ univ ^ p * ‖m - c‖ₑ ^ p ≤ μ univ ^ (p - 1) * M := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact (ENNReal.rpow_le_rpow h1 hp0.le).trans hD1
  have h3 : μ univ * ‖m - c‖ₑ ^ p ≤ M := by
    have hne0 : μ univ ^ (p - 1) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hμ) (measure_ne_top _ _)).ne'
    have hnet : μ univ ^ (p - 1) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top _ _)
    have : μ univ ^ p = μ univ ^ (p - 1) * μ univ := by
      have := ENNReal.rpow_add (p - 1) 1 (x := μ univ) hμ (measure_ne_top _ _)
      rw [ENNReal.rpow_one, sub_add_cancel] at this
      exact this
    rw [this, mul_assoc] at h2
    exact (ENNReal.mul_le_mul_iff_right hne0 hnet).1 h2
  calc ∫⁻ x, ‖f x - m‖ₑ ^ p ∂μ
      ≤ ∫⁻ x, 2 ^ (p - 1) * (‖f x - c‖ₑ ^ p + ‖m - c‖ₑ ^ p) ∂μ := by
        refine lintegral_mono fun x => ?_
        calc ‖f x - m‖ₑ ^ p ≤ (‖f x - c‖ₑ + ‖m - c‖ₑ) ^ p := by
              gcongr
              calc ‖f x - m‖ₑ = ‖(f x - c) - (m - c)‖ₑ := by congr 1; ring
                _ ≤ _ := eNorm_sub_le
          _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ = 2 ^ (p - 1) * (∫⁻ x, ‖f x - c‖ₑ ^ p ∂μ + μ univ * ‖m - c‖ₑ ^ p) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_add_right _ measurable_const, lintegral_const, mul_comm (μ univ)]
    _ ≤ 2 ^ (p - 1) * (M + M) := by gcongr
    _ = 2 ^ p * M := by
        rw [← two_mul, ← mul_assoc]
        congr 1
        have := ENNReal.rpow_add (p - 1) 1 (x := 2) (by norm_num) (by norm_num)
        rw [ENNReal.rpow_one, sub_add_cancel] at this
        rw [this]

/-- One-point Poincaré inequality on an interval. -/
lemma lintegral_pt_poincare_1d {φ : ℝ → ℝ} {a b : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo a b))
    {p : ℝ} (hp : 1 ≤ p) {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    ∫⁻ s in Ioo a b, ‖φ τ - φ s‖ₑ ^ p ≤
      ENNReal.ofReal (b - a) ^ p * ∫⁻ t in Ioo a b, ‖deriv φ t‖ₑ ^ p := by
  have hcont : ContinuousOn (deriv φ) (Ioo a b) :=
    hφ.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hmeas : AEMeasurable (fun t => ‖deriv φ t‖ₑ) (volume.restrict (Ioo a b)) :=
    (hcont.aemeasurable measurableSet_Ioo).eNorm
  have h1 := lintegral_rpow_le_mul (volume.restrict (Ioo a b)) hp hmeas
  have hμ : (volume.restrict (Ioo a b)) univ = ENNReal.ofReal (b - a) := by simp
  rw [hμ] at h1
  calc ∫⁻ s in Ioo a b, ‖φ τ - φ s‖ₑ ^ p
      ≤ ∫⁻ s in Ioo a b, (∫⁻ t in Ioo a b, ‖deriv φ t‖ₑ) ^ p := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        exact ENNReal.rpow_le_rpow (enorm_sub_le_lintegral_deriv hφ hτ hs) (by linarith)
    _ = ENNReal.ofReal (b - a) * (∫⁻ t in Ioo a b, ‖deriv φ t‖ₑ) ^ p := by
        rw [setLIntegral_const, mul_comm]
        simp
    _ ≤ ENNReal.ofReal (b - a) *
          (ENNReal.ofReal (b - a) ^ (p - 1) * ∫⁻ t in Ioo a b, ‖deriv φ t‖ₑ ^ p) := by
        gcongr
    _ = ENNReal.ofReal (b - a) ^ p * ∫⁻ t in Ioo a b, ‖deriv φ t‖ₑ ^ p := by
        rw [← mul_assoc]
        congr 1
        have h0 : ENNReal.ofReal (b - a) ≠ 0 := by
          simpa using sub_pos.2 (hτ.1.trans hτ.2)
        have := ENNReal.rpow_add (p - 1) 1 (x := ENNReal.ofReal (b - a)) h0 ENNReal.ofReal_ne_top
        rw [ENNReal.rpow_one, sub_add_cancel] at this
        rw [this, mul_comm]

/-- Fubini/Tonelli for the triangle `{c < x < t ≤ e}`. -/
lemma lintegral_triangle {c e : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Ioc c e, ∫⁻ t in Ioc x e, g t = ∫⁻ t in Ioc c e, ENNReal.ofReal (t - c) * g t := by
  have h1 : ∀ x ∈ Ioc c e, ∫⁻ t in Ioc x e, g t = ∫⁻ t in Ioc c e, (Ioi x).indicator g t := by
    intro x hx
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    congr 2
    ext t; simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hx.1.trans h1, h2⟩
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
  rw [setLIntegral_congr_fun measurableSet_Ioc h1]
  have hF : Measurable (Function.uncurry fun x t : ℝ => (Ioi x).indicator g t) := by
    have : (Function.uncurry fun x t : ℝ => (Ioi x).indicator g t) =
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => g p.2) := by
      ext ⟨x, t⟩; simp [Set.indicator, Function.uncurry]
    rw [this]
    exact (hg.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have : ∀ x, (Ioi x).indicator g t = (Iio t).indicator (fun _ => g t) x := by
    intro x; simp [Set.indicator]
  simp_rw [this]
  rw [lintegral_indicator measurableSet_Iio, setLIntegral_const,
    Measure.restrict_apply measurableSet_Iio]
  have : Iio t ∩ Ioc c e = Ioo c t := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans ht.2⟩
  rw [this, Real.volume_Ioo, mul_comm]

/-- `lintegral_triangle` for a.e.-measurable `g`. -/
lemma lintegral_triangle' {c e : ℝ} {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioc c e))) :
    ∫⁻ x in Ioc c e, ∫⁻ t in Ioc x e, g t = ∫⁻ t in Ioc c e, ENNReal.ofReal (t - c) * g t := by
  have hae : g =ᵐ[volume.restrict (Ioc c e)] hg.mk g := hg.ae_eq_mk
  have h1 : ∀ x ∈ Ioc c e, ∫⁻ t in Ioc x e, g t = ∫⁻ t in Ioc x e, hg.mk g t := by
    intro x hx
    refine lintegral_congr_ae ?_
    have hsub : Ioc x e ⊆ Ioc c e := Ioc_subset_Ioc_left hx.1.le
    have := ae_restrict_of_ae_restrict_of_subset hsub hae
    exact this
  rw [setLIntegral_congr_fun measurableSet_Ioc h1, lintegral_triangle hg.measurable_mk]
  exact lintegral_congr_ae (by filter_upwards [hae] with t ht; rw [ht])

/-- Pointwise bound for `p > 1`: `|φ x - φ e|^p ≤ p ∫_x^e |φ - φ e|^{p-1} |φ'|`. -/
lemma pointwise_hardy {φ : ℝ → ℝ} {a b x e : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo a b)) {p : ℝ}
    (hp : 1 < p) (hxe : x ≤ e) (hsub : Icc x e ⊆ Ioo a b) :
    ‖φ x - φ e‖ₑ ^ p ≤ ∫⁻ t in Ioc x e,
      ENNReal.ofReal p * (‖φ t - φ e‖ₑ ^ (p - 1) * ‖deriv φ t‖ₑ) := by
  set h : ℝ → ℝ := fun y => |φ y - φ e| ^ p with hh
  have hh1 : ContDiffOn ℝ 1 h (Ioo a b) := by
    have := (contDiff_norm_rpow (E := ℝ) hp).comp_contDiffOn (hφ.sub (contDiffOn_const (c := φ e)))
    simpa [hh, Function.comp_def, Real.norm_eq_abs] using this
  have hdiff : ∀ t ∈ Ioo a b, HasDerivAt φ (deriv φ t) t := fun t ht =>
    ((hφ.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hderiv : ∀ t ∈ Ioo a b, deriv h t = p * |φ t - φ e| ^ (p - 2) * (φ t - φ e) * deriv φ t := by
    intro t ht
    have := (hasDerivAt_abs_rpow (φ t - φ e) hp).comp t ((hdiff t ht).sub_const (φ e))
    exact this.deriv
  have hb : ∀ t ∈ Ioo a b,
      ‖deriv h t‖ₑ = ENNReal.ofReal p * (‖φ t - φ e‖ₑ ^ (p - 1) * ‖deriv φ t‖ₑ) := by
    intro t ht
    rw [hderiv t ht]
    set y := φ t - φ e
    have : |p * |y| ^ (p - 2) * y * deriv φ t| = p * (|y| ^ (p - 1) * |deriv φ t|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
      rcases eq_or_ne y 0 with hy | hy
      · simp [hy, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · have : |y| ^ (p - 2) * |y| = |y| ^ (p - 1) := by
          rw [← Real.rpow_add_one (abs_pos.2 hy).ne']; ring_nf
        rw [← this]; ring
    rw [Real.eNorm_eq_ofReal_abs, this, ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs y,
      Real.eNorm_eq_ofReal_abs (deriv φ t),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg y) (by linarith)]
  have hF := enorm_sub_le_lintegral_Ioc hh1 hxe hsub
  have he : h e = 0 := by simp [hh, Real.zero_rpow (by linarith : p ≠ 0)]
  have hx : ‖h e - h x‖ₑ = ‖φ x - φ e‖ₑ ^ p := by
    rw [he, zero_sub, eNorm_neg, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      hh]
    simp only
    rw [abs_of_nonneg (by positivity), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
  rw [← hx]
  refine hF.trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioc fun t ht => hb t ?_))
  exact hsub ⟨ht.1.le, ht.2⟩

lemma holderConjugate_aux {p : ℝ} (hp : 1 < p) : (p / (p - 1)).HolderConjugate p := by
  constructor
  · field_simp; ring
  · exact div_pos (by linarith) (by linarith)
  · linarith

/-- Hardy-type estimate (core of Lemma 5.6), on a compact subinterval `[c,e] ⊆ (a,b)`:
`∫_c^e |φ - φ(e)|^p ≤ p^p ∫_c^e ((t-a)|φ'|)^p`. -/
lemma hardy_core {φ : ℝ → ℝ} {a b c e : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo a b)) {p : ℝ} (hp : 1 ≤ p)
    (hac : a < c) (heb : e < b) :
    ∫⁻ x in Ioc c e, ‖φ x - φ e‖ₑ ^ p ≤
      ENNReal.ofReal p ^ p * ∫⁻ t in Ioc c e, (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) ^ p := by
  have hsubI : Icc c e ⊆ Ioo a b := fun t ht => ⟨hac.trans_le ht.1, ht.2.trans_lt heb⟩
  have hcont : ContinuousOn (deriv φ) (Ioo a b) :=
    hφ.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hD : ∫⁻ t in Ioc c e, ‖deriv φ t‖ₑ < ∞ := by
    have : IntegrableOn (deriv φ) (Icc c e) := (hcont.mono hsubI).integrableOn_Icc
    exact (this.mono_set Ioc_subset_Icc_self).2
  have hsubx : ∀ x ∈ Ioc c e, Icc x e ⊆ Ioo a b := fun x hx =>
    (Icc_subset_Icc_left hx.1.le).trans hsubI
  have hbd : ∀ x ∈ Ioc c e, ‖φ x - φ e‖ₑ ≤ ∫⁻ t in Ioc c e, ‖deriv φ t‖ₑ := by
    intro x hx
    rw [← eNorm_neg, neg_sub]
    exact (enorm_sub_le_lintegral_Ioc hφ hx.2 (hsubx x hx)).trans
      (lintegral_mono_set (Ioc_subset_Ioc_left hx.1.le))
  have hdm : AEMeasurable (fun t => ‖deriv φ t‖ₑ) (volume.restrict (Ioc c e)) :=
    (measurable_deriv φ).eNorm.aemeasurable
  have hφm : AEMeasurable (fun t => ‖φ t - φ e‖ₑ) (volume.restrict (Ioc c e)) :=
    (((hφ.continuousOn.mono (Ioc_subset_Icc_self.trans hsubI)).aemeasurable
      measurableSet_Ioc).sub_const (φ e)).eNorm
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [ENNReal.rpow_one, ENNReal.ofReal_one, one_mul]
    calc ∫⁻ x in Ioc c e, ‖φ x - φ e‖ₑ
        ≤ ∫⁻ x in Ioc c e, ∫⁻ t in Ioc x e, ‖deriv φ t‖ₑ := by
          refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
          rw [← eNorm_neg, neg_sub]
          exact enorm_sub_le_lintegral_Ioc hφ hx.2 (hsubx x hx)
      _ = ∫⁻ t in Ioc c e, ENNReal.ofReal (t - c) * ‖deriv φ t‖ₑ := lintegral_triangle' hdm
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          gcongr
  · set q := p / (p - 1) with hqdef
    have hq := holderConjugate_aux hp1
    have hp0 : 0 < p := by linarith
    set A := ∫⁻ x in Ioc c e, ‖φ x - φ e‖ₑ ^ p with hA
    set B := ∫⁻ t in Ioc c e, (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) ^ p with hB
    have hG : AEMeasurable (fun t => ENNReal.ofReal p * (‖φ t - φ e‖ₑ ^ (p - 1) * ‖deriv φ t‖ₑ))
        (volume.restrict (Ioc c e)) :=
      aemeasurable_const.mul ((hφm.pow_const _).mul hdm)
    have hA1 : A ≤ ∫⁻ t in Ioc c e, ENNReal.ofReal (t - c) *
        (ENNReal.ofReal p * (‖φ t - φ e‖ₑ ^ (p - 1) * ‖deriv φ t‖ₑ)) := by
      rw [← lintegral_triangle' hG]
      refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
      exact pointwise_hardy hφ hp1 hx.2 (hsubx x hx)
    have hA2 : A ≤ ENNReal.ofReal p * ∫⁻ t in Ioc c e,
        ‖φ t - φ e‖ₑ ^ (p - 1) * (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine hA1.trans (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
      have : ENNReal.ofReal (t - c) ≤ ENNReal.ofReal (t - a) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      calc ENNReal.ofReal (t - c) * (ENNReal.ofReal p * (‖φ t - φ e‖ₑ ^ (p - 1) * ‖deriv φ t‖ₑ))
          = ENNReal.ofReal p *
              (‖φ t - φ e‖ₑ ^ (p - 1) * (ENNReal.ofReal (t - c) * ‖deriv φ t‖ₑ)) := by ring
        _ ≤ _ := by gcongr
    have hA3 : (∫⁻ t in Ioc c e, ‖φ t - φ e‖ₑ ^ (p - 1) * (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ)) ≤
        A ^ (1 / q) * B ^ (1 / p) := by
      have := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc c e)) hq
        (f := fun t => ‖φ t - φ e‖ₑ ^ (p - 1))
        (g := fun t => ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) (hφm.pow_const _)
        ((ENNReal.measurable_ofReal.comp (measurable_id.sub_const a)).aemeasurable.mul hdm)
      simp only [Pi.mul_apply] at this
      convert this using 3
      refine lintegral_congr fun t => ?_
      rw [← ENNReal.rpow_mul]
      congr 1
      field_simp
    have hAtop : A ≠ ∞ := by
      refine ne_of_lt ?_
      calc A ≤ ∫⁻ x in Ioc c e, (∫⁻ t in Ioc c e, ‖deriv φ t‖ₑ) ^ p :=
            setLIntegral_mono' measurableSet_Ioc fun x hx =>
              ENNReal.rpow_le_rpow (hbd x hx) hp0.le
        _ < ∞ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le hD.ne) (by simp)
    rcases eq_or_ne A 0 with hA0 | hA0
    · rw [hA0]; exact zero_le
    have hpq : 1 / q + 1 / p = 1 := by
      have : (p / (p - 1))⁻¹ + p⁻¹ = 1 := hq.inv_add_inv_eq_one
      rw [one_div, one_div]; exact this
    have hne1 : A ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hAtop).ne'
    have hne2 : A ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hAtop
    have hsplit : A = A ^ (1 / q) * A ^ (1 / p) := by
      rw [← ENNReal.rpow_add _ _ hA0 hAtop, hpq, ENNReal.rpow_one]
    have h5 : A ^ (1 / q) * A ^ (1 / p) ≤ A ^ (1 / q) * (ENNReal.ofReal p * B ^ (1 / p)) := by
      rw [← hsplit]
      calc A ≤ _ := hA2
        _ ≤ ENNReal.ofReal p * (A ^ (1 / q) * B ^ (1 / p)) := by gcongr
        _ = _ := by ring
    have h6 := (ENNReal.mul_le_mul_iff_right hne1 hne2).1 h5
    have h7 := ENNReal.rpow_le_rpow h6 hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h7
    have e : 1 / p * p = 1 := by field_simp
    rw [e, ENNReal.rpow_one, ENNReal.rpow_one] at h7
    exact h7

lemma eLpNorm'_rpow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {p : ℝ}
    (hp : 0 < p) : eLpNorm' f p μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one]

/-- Truncated version of Lemma 5.6 on a compact subinterval `[c,e] ⊆ (a,b)`. -/
lemma weighted_poincare_trunc {φ : ℝ → ℝ} {a b c e : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo a b)) {p : ℝ}
    (hp : 1 ≤ p) (hac : a < c) (heb : e < b) (E : Set ℝ) (α : ℝ) :
    volume (E ∩ Ioc c e) * ∫⁻ x in Ioc c e, ‖φ x - α‖ₑ ^ p ≤
      (2 * ENNReal.ofReal p) ^ p * 2 ^ (p - 1) * ENNReal.ofReal (e - c) *
        ((∫⁻ x in E ∩ Ioc c e, ‖φ x - α‖ₑ ^ p) +
          ∫⁻ t in Ioc c e, (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hsubI : Icc c e ⊆ Ioo a b := fun t ht => ⟨hac.trans_le ht.1, ht.2.trans_lt heb⟩
  set β := φ e with hβ
  set μI : Measure ℝ := volume.restrict (Ioc c e) with hμI
  set μE : Measure ℝ := volume.restrict (E ∩ Ioc c e) with hμE
  have hμ : μE ≤ μI := Measure.restrict_mono inter_subset_right le_rfl
  have hφm : AEStronglyMeasurable φ μI :=
    (hφ.continuousOn.mono (Ioc_subset_Icc_self.trans hsubI)).aestronglyMeasurable measurableSet_Ioc
  have hf1 : AEStronglyMeasurable (fun x => φ x - α) μI := hφm.sub aestronglyMeasurable_const
  have hf2 : AEStronglyMeasurable (fun x => φ x - β) μI := hφm.sub aestronglyMeasurable_const
  have hf1E : AEStronglyMeasurable (fun x => φ x - α) μE := hf1.mono_measure hμ
  have hf2E : AEStronglyMeasurable (fun x => φ x - β) μE := hf2.mono_measure hμ
  set X := eLpNorm' (fun x => φ x - α) p μI
  set F := eLpNorm' (fun x => φ x - α) p μE
  set S := eLpNorm' (fun x => φ x - β) p μI
  set B := ∫⁻ t in Ioc c e, (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) ^ p with hB
  set G := B ^ (1 / p) with hG
  set k : ℝ≥0∞ := ‖α - β‖ₑ with hk
  set m := volume (E ∩ Ioc c e) with hm
  set eE := m ^ (1 / p) with heE
  set eI := ENNReal.ofReal (e - c) ^ (1 / p) with heI
  have hμIu : μI univ = ENNReal.ofReal (e - c) := by simp [hμI]
  have hμEu : μE univ = m := by simp [hμE, hm]
  have hmle : m ≤ ENNReal.ofReal (e - c) := by
    rw [hm, ← Real.volume_Ioc]; exact measure_mono inter_subset_right
  have h4 : eE ≤ eI := ENNReal.rpow_le_rpow hmle (by positivity)
  -- L1
  have h1 : k * eE ≤ F + S := by
    have hc : eLpNorm' (fun _ : ℝ => α - β) p μE = k * eE := by
      rw [eLpNorm'_const _ hp0, hμEu]
    have hsplit : (fun _ : ℝ => α - β) = (fun x => φ x - β) + (-(fun x => φ x - α)) := by
      funext x; simp
    rw [← hc, hsplit]
    refine (eLpNorm'_add_le hf2E hf1E.neg hp).trans ?_
    rw [eLpNorm'_neg, add_comm]
    gcongr
    exact eLpNorm'_mono_measure _ hμ hp0.le
  -- L2
  have h2 : X ≤ S + k * eI := by
    have hc : eLpNorm' (fun _ : ℝ => β - α) p μI = k * eI := by
      rw [eLpNorm'_const _ hp0, hμIu, hk, ← eNorm_neg, neg_sub]
    have hsplit : (fun x => φ x - α) = (fun x => φ x - β) + (fun _ : ℝ => β - α) := by
      funext x; simp
    rw [← hc]
    calc X = eLpNorm' ((fun x => φ x - β) + (fun _ : ℝ => β - α)) p μI := by rw [← hsplit]
      _ ≤ _ := eLpNorm'_add_le hf2 aestronglyMeasurable_const hp
  -- L3
  have h3 : S ≤ ENNReal.ofReal p * G := by
    have := hardy_core hφ hp hac heb
    have h5 := ENNReal.rpow_le_rpow this (by positivity : (0:ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h5
    exact h5
  -- combine
  have h6 : eE * X ≤ (2 * ENNReal.ofReal p) * (F + G) * eI := by
    have hP : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
    calc eE * X ≤ eE * (S + k * eI) := by gcongr
      _ = eE * S + (k * eE) * eI := by ring
      _ ≤ eI * S + (F + S) * eI := by gcongr
      _ = eI * (F + 2 * S) := by ring
      _ ≤ eI * (F + 2 * (ENNReal.ofReal p * G)) := by gcongr
      _ ≤ eI * ((2 * ENNReal.ofReal p) * (F + G)) := by
          gcongr
          calc F + 2 * (ENNReal.ofReal p * G) = F + (2 * ENNReal.ofReal p) * G := by ring
            _ ≤ (2 * ENNReal.ofReal p) * F + (2 * ENNReal.ofReal p) * G := by
                gcongr
                calc F = 1 * F := (one_mul _).symm
                  _ ≤ _ := by gcongr; calc (1:ℝ≥0∞) ≤ 1 * 1 := by simp
                                  _ ≤ 2 * ENNReal.ofReal p := by gcongr; norm_num
            _ = _ := by ring
      _ = _ := by ring
  have h7 := ENNReal.rpow_le_rpow h6 hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at h7
  have e1 : eE ^ p = m := by
    rw [heE, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have e2 : eI ^ p = ENNReal.ofReal (e - c) := by
    rw [heI, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have e3 : X ^ p = ∫⁻ x in Ioc c e, ‖φ x - α‖ₑ ^ p := eLpNorm'_rpow_eq hp0
  have e4 : F ^ p = ∫⁻ x in E ∩ Ioc c e, ‖φ x - α‖ₑ ^ p := eLpNorm'_rpow_eq hp0
  have e5 : G ^ p = B := by
    rw [hG, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  rw [e1, e2, e3] at h7
  have h8 : (F + G) ^ p ≤ 2 ^ (p - 1) * (F ^ p + G ^ p) :=
    ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
  rw [e4, e5] at h8
  calc m * ∫⁻ x in Ioc c e, ‖φ x - α‖ₑ ^ p ≤ _ := h7
    _ ≤ (2 * ENNReal.ofReal p) ^ p * (2 ^ (p - 1) * ((∫⁻ x in E ∩ Ioc c e, ‖φ x - α‖ₑ ^ p) + B)) *
          ENNReal.ofReal (e - c) := by gcongr
    _ = _ := by ring

lemma tendsto_setLIntegral_of_monotone (f : ℝ → ℝ≥0∞) (S : ℕ → Set ℝ) (hS : Monotone S) :
    Tendsto (fun n => ∫⁻ x in S n, f x) atTop (𝓝 (∫⁻ x in ⋃ n, S n, f x)) := by
  rw [setLIntegral_iUnion_of_directed f hS.directed_le]
  exact tendsto_atTop_iSup fun m n h => lintegral_mono_set (hS h)

/-- **Lemma 5.6** (Conti–Zwicknagl), weighted one-dimensional Poincaré inequality.
For `φ ∈ C¹(a,b)`, `E ⊆ (a,b)` measurable, `α ∈ ℝ`, `p ∈ [1,∞)`:
`|E| ∫_I |φ-α|^p ≤ c_p |I| (∫_E |φ-α|^p + ∫_I ((t-a)|φ'|)^p)` with `c_p = (2p)^p 2^{p-1}`.
(Multiplicative form, so no division by `|E|`; if `|E| = 0` it is trivial.) -/
theorem weighted_poincare_1d {φ : ℝ → ℝ} {a b : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo a b)) {p : ℝ}
    (hp : 1 ≤ p) {E : Set ℝ} (hE : E ⊆ Ioo a b) (α : ℝ) :
    volume E * ∫⁻ x in Ioo a b, ‖φ x - α‖ₑ ^ p ≤
      (2 * ENNReal.ofReal p) ^ p * 2 ^ (p - 1) * ENNReal.ofReal (b - a) *
        ((∫⁻ x in E, ‖φ x - α‖ₑ ^ p) +
          ∫⁻ t in Ioo a b, (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) ^ p) := by
  rcases eq_or_ne (volume E) 0 with h0 | h0
  · simp [h0]
  have hab : a < b := by
    by_contra h
    have : Ioo a b = ∅ := Ioo_eq_empty (not_lt.2 (not_lt.1 h))
    rw [this] at hE
    exact h0 (by simp [subset_empty_iff.1 hE])
  have hp0 : 0 < p := by linarith
  set δ : ℕ → ℝ := fun n => (b - a) / ((n : ℝ) + 3) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => div_pos (by linarith) (by positivity)
  have hδanti : Antitone δ := by
    intro m n hmn
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hδ1 : ∀ n, 2 * δ n < b - a := by
    intro n
    have : 2 * ((b - a) / ((n : ℝ) + 3)) < b - a := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact this
  set S : ℕ → Set ℝ := fun n => Ioc (a + δ n) (b - δ n) with hS
  have hSmono : Monotone S := by
    intro m n hmn
    exact Ioc_subset_Ioc (by linarith [hδanti hmn]) (by linarith [hδanti hmn])
  have hSU : ⋃ n, S n = Ioo a b := by
    ext x
    simp only [mem_iUnion, hS, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      have := hδpos n
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / min (x - a) (b - x))
      have hm : 0 < min (x - a) (b - x) := lt_min (by linarith) (by linarith)
      have : δ n < min (x - a) (b - x) := by
        calc δ n = (b - a) / ((n : ℝ) + 3) := rfl
          _ ≤ (b - a) / n := by
              apply div_le_div_of_nonneg_left (by linarith) _ (by linarith)
              have : (b - a) / min (x - a) (b - x) > 0 := div_pos (by linarith) hm
              rw [gt_iff_lt] at this
              have : (0:ℝ) < n := this.trans hn
              exact this
          _ < min (x - a) (b - x) := by
              rw [div_lt_iff₀ (by
                have : (b - a) / min (x - a) (b - x) > 0 := div_pos (by linarith) hm
                exact lt_trans this hn)]
              rw [div_lt_iff₀ hm] at hn
              linarith
      exact ⟨n, by linarith [min_le_left (x - a) (b - x)],
        by linarith [min_le_right (x - a) (b - x)]⟩
  set R := (2 * ENNReal.ofReal p) ^ p * 2 ^ (p - 1) * ENNReal.ofReal (b - a) *
        ((∫⁻ x in E, ‖φ x - α‖ₑ ^ p) +
          ∫⁻ t in Ioo a b, (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) ^ p) with hR
  have key : ∀ n, volume (E ∩ S n) * ∫⁻ x in S n, ‖φ x - α‖ₑ ^ p ≤ R := by
    intro n
    have hd := hδpos n
    have hd1 := hδ1 n
    refine (weighted_poincare_trunc hφ hp (c := a + δ n) (e := b - δ n) (by linarith)
      (by linarith) E α).trans ?_
    have hsubS : S n ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : ENNReal.ofReal ((b - δ n) - (a + δ n)) ≤ ENNReal.ofReal (b - a) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ∫⁻ x in E ∩ S n, ‖φ x - α‖ₑ ^ p ≤ ∫⁻ x in E, ‖φ x - α‖ₑ ^ p :=
      lintegral_mono_set inter_subset_left
    have h3 : ∫⁻ t in S n, (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) ^ p ≤
        ∫⁻ t in Ioo a b, (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) ^ p := lintegral_mono_set hsubS
    rw [hR]
    gcongr
  have hlim1 : Tendsto (fun n => volume (E ∩ S n)) atTop (𝓝 (volume E)) := by
    have := tendsto_measure_iUnion_atTop (μ := volume) (s := fun n => E ∩ S n)
      (fun m n h => inter_subset_inter_right _ (hSmono h))
    rwa [← inter_iUnion, hSU, inter_eq_left.2 hE] at this
  have hlim2 := tendsto_setLIntegral_of_monotone (fun x => ‖φ x - α‖ₑ ^ p) S hSmono
  rw [hSU] at hlim2
  have hfin : volume E ≠ ∞ := ne_of_lt (lt_of_le_of_lt (measure_mono hE) (by simp))
  exact le_of_tendsto' (ENNReal.Tendsto.mul hlim1 (Or.inl h0) hlim2 (Or.inr hfin)) key

/-- Division form of Lemma 5.6 (when `0 < |E|`):
`∫_I |φ-α|^p ≤ c_p (|I|/|E|) [∫_E |φ-α|^p + ∫_I ((t-a)|φ'|)^p]`. -/
theorem weighted_poincare_1d_div {φ : ℝ → ℝ} {a b : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo a b)) {p : ℝ}
    (hp : 1 ≤ p) {E : Set ℝ} (hE : E ⊆ Ioo a b) (hE0 : 0 < volume E) (α : ℝ) :
    ∫⁻ x in Ioo a b, ‖φ x - α‖ₑ ^ p ≤
      (2 * ENNReal.ofReal p) ^ p * 2 ^ (p - 1) * (ENNReal.ofReal (b - a) / volume E) *
        ((∫⁻ x in E, ‖φ x - α‖ₑ ^ p) +
          ∫⁻ t in Ioo a b, (ENNReal.ofReal (t - a) * ‖deriv φ t‖ₑ) ^ p) := by
  have hfin : volume E ≠ ∞ := ne_of_lt (lt_of_le_of_lt (measure_mono hE) (by simp))
  have h := weighted_poincare_1d hφ hp hE α
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hE0.ne') (Or.inl hfin)] at h
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

/-- Reflection `t ↦ a + b - t` is measure preserving and an involution of `Ioo a b`. -/
theorem weighted_poincare_1d_mirror {φ : ℝ → ℝ} {a b : ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioo a b)) {p : ℝ}
    (hp : 1 ≤ p) {E : Set ℝ} (hE : E ⊆ Ioo a b) (α : ℝ) :
    volume E * ∫⁻ x in Ioo a b, ‖φ x - α‖ₑ ^ p ≤
      (2 * ENNReal.ofReal p) ^ p * 2 ^ (p - 1) * ENNReal.ofReal (b - a) *
        ((∫⁻ x in E, ‖φ x - α‖ₑ ^ p) +
          ∫⁻ t in Ioo a b, (ENNReal.ofReal (b - t) * ‖deriv φ t‖ₑ) ^ p) := by
  set r : ℝ → ℝ := fun t => a + b - t with hr
  have hmp : MeasurePreserving r volume volume := volume.measurePreserving_sub_left (a + b)
  have hemb : MeasurableEmbedding r := (Homeomorph.subLeft (a + b)).measurableEmbedding
  have hrr : ∀ t, r (r t) = t := fun t => by simp [hr]
  have hIoo : r ⁻¹' Ioo a b = Ioo a b := by
    ext t; simp only [hr, mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  have hψ : ContDiffOn ℝ 1 (φ ∘ r) (Ioo a b) := by
    refine hφ.comp (contDiff_const.sub contDiff_id).contDiffOn ?_
    intro t ht
    have : t ∈ r ⁻¹' Ioo a b := by rw [hIoo]; exact ht
    exact this
  have hE' : r ⁻¹' E ⊆ Ioo a b := by
    intro t ht
    have := hE ht
    rwa [← hIoo]
  have h := weighted_poincare_1d hψ hp hE' α
  have e1 : volume (r ⁻¹' E) = volume E := hmp.measure_preimage_emb hemb E
  have e2 : ∀ (S : Set ℝ) (f : ℝ → ℝ≥0∞), ∫⁻ x in r ⁻¹' S, f (r x) = ∫⁻ x in S, f x :=
    fun S f => hmp.setLIntegral_comp_preimage_emb hemb f S
  have e3 : ∀ t, deriv (φ ∘ r) t = - deriv φ (r t) := fun t => by
    simp only [Function.comp_def, hr]
    exact deriv_comp_const_sub φ (a + b) t
  rw [e1] at h
  have h2 := e2 (Ioo a b) (fun x => ‖φ x - α‖ₑ ^ p)
  rw [hIoo] at h2
  have h3 := e2 E (fun x => ‖φ x - α‖ₑ ^ p)
  have h4 := e2 (Ioo a b) (fun s => (ENNReal.ofReal (b - s) * ‖deriv φ s‖ₑ) ^ p)
  rw [hIoo] at h4
  simp only [Function.comp_apply] at h
  have h5 : ∀ t, (ENNReal.ofReal (t - a) * ‖deriv (φ ∘ r) t‖ₑ) ^ p =
      (fun s => (ENNReal.ofReal (b - s) * ‖deriv φ s‖ₑ) ^ p) (r t) := by
    intro t
    change _ = (ENNReal.ofReal (b - r t) * ‖deriv φ (r t)‖ₑ) ^ p
    have : b - r t = t - a := by simp only [hr]; ring
    rw [e3, eNorm_neg, this]
  simp_rw [h5, h4, h3] at h
  simpa [h2] using h

/-- Plain 1D Poincaré inequality with the mean: `∫_I |φ - ⨍φ|^p ≤ 2^p |I|^p ∫_I |φ'|^p`. -/
theorem poincare_1d_mean {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hφ : ContDiffOn ℝ 1 φ (Ioo a b))
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x in Ioo a b, ‖φ x - ⨍ y in Ioo a b, φ y‖ₑ ^ p ≤
      2 ^ p * ENNReal.ofReal (b - a) ^ p * ∫⁻ t in Ioo a b, ‖deriv φ t‖ₑ ^ p := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have hτ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h := lintegral_sub_average_le (volume.restrict (Ioo a b)) hp
    ((hφ.continuousOn.aestronglyMeasurable measurableSet_Ioo)) (c := φ ((a + b) / 2))
    (M := ENNReal.ofReal (b - a) ^ p * ∫⁻ t in Ioo a b, ‖deriv φ t‖ₑ ^ p) (by
      simp_rw [eNorm_sub_rev (φ _) (φ ((a + b) / 2))]
      exact lintegral_pt_poincare_1d hφ hp hτ)
  rw [mul_assoc]
  exact h

end Sobolev
