-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti, Scott Armstrong, Julia Kempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Scott Armstrong, Julia Kempe
-/
import Sobolev.DeGiorgi.StampacchiaTruncation

/-!
# Stampacchia's zero-set theorem for general `p`

The weak gradient of `u` vanishes a.e. on `{u = 0}`, for `u ∈ W^{1,p}(Ω)`, `1 ≤ p` (the library
version `weakGrad_ae_eq_zero_on_zeroSet` is stated for `p = 2`).

Approach: everything is reduced to `W^{1,1}`-type information, i.e. local integrability of `u`
and of the weak gradient `G`.
1. mollification converges in `L^p(ℝ^d)`, `1 ≤ p < ∞`, and commutes with weak derivatives on
   `ℝ^d` (library lemmas `tendsto_eLpNorm_normedConvolution_sub`,
   `tendsto_eLpNorm_fderiv_normedConvolution_sub` from `SobolevSpace/Approximation.lean`);
2. chain rule `∂ᵢ Φ(v) = Φ'(v) gᵢ` for `v, gᵢ ∈ L¹(ℝ^d)`, `Φ` smooth with `Φ(0) = 0`, `Φ'`
   bounded (via mollification and an a.e. convergent subsequence);
3. the truncation argument of `StampacchiaTruncation.lean` on `ℝ^d` (with the library's smooth
   truncations `exists_smooth_trunc`);
4. localization: `χ u` with a smooth cutoff `χ` equal to `1` near a point of `Ω`.

Provenance: `exists_smooth_approx_univ` is adapted from
`exists_smooth_compactSupport_W1p_approx_univ` (`SobolevSpace/Approximation.lean`) and
`ae_eq_zero_on_zeroSet_univ` from `weakGrad_integral_test_eq_zero` (`StampacchiaTruncation.lean`),
both in the Lean project DeGiorgi by S. Armstrong and J. Kempe (Apache License 2.0, see
`Sobolev/DeGiorgi/NOTICE`). The other declarations are new.

Apart from the adapted code listed above, the code was written by Claude Opus 5.5 (Anthropic),
under the guidance of the author.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise

namespace Sobolev

open DeGiorgi

namespace ZeroSetP

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

local notation "Lsm" => ContinuousLinearMap.lsmul ℝ ℝ

/-! ### Smooth approximation on `ℝ^d` for `1 ≤ p < ∞` -/

/-- Mollification of `u ∈ L^p(ℝ^d)` with weak partial derivative `g ∈ L^p(ℝ^d)`, `1 ≤ p < ∞`
(wrapper around the library lemmas `tendsto_eLpNorm_normedConvolution_sub` and
`tendsto_eLpNorm_fderiv_normedConvolution_sub`). -/
theorem exists_smooth_approx_univ {p : ℝ} (hp_le : 1 ≤ p) {u g : E → ℝ} {i : Fin d}
    (hu_memLp : MemLp u (ENNReal.ofReal p) volume)
    (hGi_memLp : MemLp g (ENNReal.ofReal p) volume)
    (hw : HasWeakPartialDeriv i g u Set.univ) :
    ∃ φ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) ∧
      Tendsto (fun n => eLpNorm
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - g x)
          (ENNReal.ofReal p) volume) atTop (nhds 0) := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp_le : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  refine ⟨fun n => (shrinkingBump (d := d) n).normed volume ⋆[Lsm, volume] u, fun n => ?_,
    tendsto_eLpNorm_normedConvolution_sub (d := d) hp_le hu_memLp,
    tendsto_eLpNorm_fderiv_normedConvolution_sub (d := d) hp_le hu_memLp hGi_memLp hw⟩
  exact (shrinkingBump (d := d) n).hasCompactSupport_normed.contDiff_convolution_left
    (L := Lsm) (shrinkingBump (d := d) n).contDiff_normed (hu_memLp.locallyIntegrable hp_enn)

/-! ### Chain rule on `ℝ^d` for `W^{1,1}` -/

/-- `L¹` convergence implies eventual integrability of the differences. -/
lemma eventually_integrable_sub {f : ℕ → E → ℝ} {g : E → ℝ}
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 1 volume) atTop (nhds 0)) :
    ∀ᶠ n in atTop, Integrable (fun x => f n x - g x) volume := by
  filter_upwards [h.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))] with n hn
  exact memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr
    (hn.trans ENNReal.one_lt_top))

/-- **Chain rule** on `ℝ^d` for `v ∈ L¹` with weak partial derivative `g ∈ L¹`: for `Φ` smooth
with `Φ(0) = 0` and `Φ'` bounded, `∂ᵢ Φ(v) = Φ'(v) g` weakly. -/
theorem chain_rule_univ {v g : E → ℝ} {i : Fin d} (hv : Integrable v) (hg : Integrable g)
    (hw : HasWeakPartialDeriv i g v Set.univ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0) {M : ℝ}
    (hM : ∀ t, |deriv Φ t| ≤ M)
    (φ : E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ) :
    ∫ x, Φ (v x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x, (deriv Φ (v x) * g x) * φ x := by
  set ei : E := EuclideanSpace.single i 1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hΦ'c : Continuous (deriv Φ) := hΦ.continuous_deriv (by simp)
  have hΦ_lip : ∀ s t, |Φ s - Φ t| ≤ M * |s - t| := by
    intro s t
    have := (lipschitzWith_of_nnNorm_deriv_le (C := M.toNNReal) hΦd (fun x => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM0, Real.norm_eq_abs]
      exact hM x)).dist_le_mul s t
    simpa [Real.dist_eq, Real.coe_toNNReal M hM0] using this
  set Dφ : E → ℝ := fun x => (fderiv ℝ φ x) ei
  have hDφ_cont : Continuous Dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφ_cs : HasCompactSupport Dφ := hφ_cs.fderiv_apply (𝕜 := ℝ) ei
  obtain ⟨C₁, hC₁⟩ := hDφ_cont.norm.bddAbove_range_of_hasCompactSupport hDφ_cs.norm
  obtain ⟨C₂, hC₂⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hφ_cs.norm
  have hB1 : ∀ x, |Dφ x| ≤ C₁ := fun x => by
    simpa [Real.norm_eq_abs] using hC₁ (mem_range_self x)
  have hB2 : ∀ x, |φ x| ≤ C₂ := fun x => by
    simpa [Real.norm_eq_abs] using hC₂ (mem_range_self x)
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hB1 0)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (hB2 0)
  have hv1 : MemLp v (ENNReal.ofReal 1) volume := by
    simpa using memLp_one_iff_integrable.2 hv
  have hg1 : MemLp g (ENNReal.ofReal 1) volume := by
    simpa using memLp_one_iff_integrable.2 hg
  obtain ⟨ψ, hψ, hψu, hψg⟩ := exists_smooth_approx_univ le_rfl hv1 hg1 hw
  simp only [ENNReal.ofReal_one] at hψu hψg
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (f := ψ) (g := v) one_ne_zero hψu).exists_seq_tendsto_ae
  set w : ℕ → E → ℝ := fun n => ψ (ns n)
  have hwu : Tendsto (fun n => eLpNorm (fun x => w n x - v x) 1 volume) atTop (nhds 0) :=
    hψu.comp hns.tendsto_atTop
  have hwg : Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (w n) x) ei - g x) 1 volume)
      atTop (nhds 0) :=
    hψg.comp hns.tendsto_atTop
  have hwc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (w n) := fun n => hψ (ns n)
  have hDw_cont : ∀ n, Continuous fun x => (fderiv ℝ (w n) x) ei := fun n =>
    ((hwc n).continuous_fderiv (by simp)).clm_apply continuous_const
  -- the smooth identity
  have hIBP : ∀ n, ∫ x, Φ (w n x) * Dφ x =
      -∫ x, (deriv Φ (w n x) * (fderiv ℝ (w n) x) ei) * φ x := by
    intro n
    have h1 := HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := i) isOpen_univ
      (f := fun x => Φ (w n x)) ((hΦ.comp (hwc n)).of_le (by exact_mod_cast le_top))
    have hfd : ∀ x, (fderiv ℝ (fun x => Φ (w n x)) x) (EuclideanSpace.single i 1) =
        deriv Φ (w n x) * (fderiv ℝ (w n) x) (EuclideanSpace.single i 1) := by
      intro x
      have := (hΦd (w n x)).hasDerivAt.comp_hasFDerivAt x
        (((hwc n).differentiable (by simp)) x).hasFDerivAt
      rw [show (fun x => Φ (w n x)) = Φ ∘ w n from rfl, this.fderiv]
      simp [smul_eq_mul]
    have h2 := h1 φ hφ hφ_cs (subset_univ _)
    simp only [Measure.restrict_univ, hfd] at h2
    exact h2
  -- left-hand side
  have hint_w := eventually_integrable_sub hwu
  have hLHS : Tendsto (fun n => ∫ x, Φ (w n x) * Dφ x) atTop
      (nhds (∫ x, Φ (v x) * Dφ x)) := by
    refine tendsto_integral_of_L1' _ ?_ ?_
    · filter_upwards [hint_w] with n hn
      have hwn : Integrable (w n) := (hn.add hv).congr (ae_of_all _ fun x => by simp)
      refine Integrable.mono' (hwn.norm.const_mul (M * C₁))
        ((hΦ.continuous.comp (hwc n).continuous).mul hDφ_cont).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      have h1 := hΦ_lip (w n x) 0
      rw [hΦ0, sub_zero, sub_zero] at h1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |Φ (w n x)| * |Dφ x| ≤ (M * |w n x|) * C₁ :=
            mul_le_mul h1 (hB1 x) (abs_nonneg _) (by positivity)
        _ = M * C₁ * |w n x| := by ring
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.const_mul hwu (Or.inr (ENNReal.ofReal_ne_top
          (r := M * C₁)))) (fun n => zero_le) (fun n => ?_)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun x => ?_) 1
      · exact ((hΦ.continuous.comp (hwc n).continuous).mul hDφ_cont).aestronglyMeasurable.sub
          ((hΦ.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable).mul
            hDφ_cont.aestronglyMeasurable)
      · simp only [Pi.sub_apply, ← sub_mul, norm_mul, Real.norm_eq_abs]
        calc |Φ (w n x) - Φ (v x)| * |Dφ x| ≤ (M * |w n x - v x|) * C₁ :=
              mul_le_mul (hΦ_lip _ _) (hB1 x) (abs_nonneg _) (by positivity)
          _ = M * C₁ * |w n x - v x| := by ring
  -- right-hand side: split `Φ'(w) ∂w φ = Φ'(w) (∂w - g) φ + Φ'(w) g φ`
  have hint_g := eventually_integrable_sub hwg
  have hA_int : ∀ᶠ n in atTop, Integrable
      (fun x => deriv Φ (w n x) * ((fderiv ℝ (w n) x) ei - g x) * φ x) := by
    filter_upwards [hint_g] with n hn
    refine Integrable.mono' (hn.norm.const_mul (M * C₂))
      (((hΦ'c.comp (hwc n).continuous).aestronglyMeasurable.mul
        hn.aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |deriv Φ (w n x)| * |(fderiv ℝ (w n) x) ei - g x| * |φ x|
        ≤ M * |(fderiv ℝ (w n) x) ei - g x| * C₂ := by
          gcongr
          · exact hM _
          · exact hB2 x
      _ = M * C₂ * |(fderiv ℝ (w n) x) ei - g x| := by ring
  have hB_int : ∀ n, Integrable (fun x => deriv Φ (w n x) * g x * φ x) := by
    intro n
    refine Integrable.mono' (hg.norm.const_mul (M * C₂))
      (((hΦ'c.comp (hwc n).continuous).aestronglyMeasurable.mul
        hg.aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |deriv Φ (w n x)| * |g x| * |φ x| ≤ M * |g x| * C₂ := by
          gcongr
          · exact hM _
          · exact hB2 x
      _ = M * C₂ * |g x| := by ring
  have hA : Tendsto (fun n => ∫ x, deriv Φ (w n x) * ((fderiv ℝ (w n) x) ei - g x) * φ x)
      atTop (nhds 0) := by
    have := tendsto_integral_of_L1' (μ := volume) (fun _ : E => (0 : ℝ)) hA_int ?_
    · simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hwg (Or.inr (ENNReal.ofReal_ne_top
        (r := M * C₂)))) (fun n => zero_le) (fun n => ?_)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun x => ?_) 1
    · exact ((((hΦ'c.comp (hwc n).continuous).aestronglyMeasurable.mul
        ((hDw_cont n).aestronglyMeasurable.sub hg.aestronglyMeasurable)).mul
        hφ.continuous.aestronglyMeasurable).sub aestronglyMeasurable_const)
    · simp only [Pi.sub_apply, sub_zero, norm_mul, Real.norm_eq_abs]
      calc |deriv Φ (w n x)| * |(fderiv ℝ (w n) x) ei - g x| * |φ x|
          ≤ M * |(fderiv ℝ (w n) x) ei - g x| * C₂ := by
            gcongr
            · exact hM _
            · exact hB2 x
        _ = M * C₂ * |(fderiv ℝ (w n) x) ei - g x| := by ring
  have hB : Tendsto (fun n => ∫ x, deriv Φ (w n x) * g x * φ x) atTop
      (nhds (∫ x, deriv Φ (v x) * g x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * C₂ * |g x|)
      (fun n => (hB_int n).aestronglyMeasurable) ((hg.norm.const_mul (M * C₂)).congr
        (ae_of_all _ fun x => by simp [Real.norm_eq_abs])) (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |deriv Φ (w n x)| * |g x| * |φ x| ≤ M * |g x| * C₂ := by
            gcongr
            · exact hM _
            · exact hB2 x
        _ = M * C₂ * |g x| := by ring
    · filter_upwards [hae] with x hx
      exact (((hΦ'c.tendsto _).comp hx).mul_const _).mul_const _
  have hRHS : Tendsto (fun n => ∫ x, (deriv Φ (w n x) * (fderiv ℝ (w n) x) ei) * φ x) atTop
      (nhds (∫ x, (deriv Φ (v x) * g x) * φ x)) := by
    have := hA.add hB
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hA_int] with n hn
    rw [← integral_add hn (hB_int n)]
    congr 1
    ext x
    ring
  have hRHS' := hRHS.neg
  simp_rw [← hIBP] at hRHS'
  exact tendsto_nhds_unique hLHS hRHS'

/-! ### Zero-set theorem on `ℝ^d` for `W^{1,1}` -/

/-- **Stampacchia on `ℝ^d`, `W^{1,1}`**: if `v, g ∈ L¹(ℝ^d)` and `g = ∂ᵢ v` weakly, then
`g = 0` a.e. on `{v = 0}`. -/
theorem ae_eq_zero_on_zeroSet_univ {v g : E → ℝ} {i : Fin d} (hv : Integrable v)
    (hv_meas : Measurable v) (hg : Integrable g) (hw : HasWeakPartialDeriv i g v Set.univ) :
    ∀ᵐ x, v x = 0 → g x = 0 := by
  set h : E → ℝ := fun x => if v x = 0 then g x else 0 with hh_def
  have hh_ind : h = (v ⁻¹' {0}).indicator g := by
    ext x; simp [hh_def, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
  suffices hgoal : ∀ᵐ x, h x = 0 by
    filter_upwards [hgoal] with x hx hvx
    simpa [hh_def, hvx] using hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ ?_
  · rw [hh_ind]
    exact (hg.indicator (hv_meas (measurableSet_singleton 0))).locallyIntegrable
  intro ψ hψ hψ_cs
  have hΦ : ∀ n : ℕ, ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ Φ 0 = 0 ∧
      (∀ s, |Φ s| ≤ 1 / ((n : ℝ) + 1)) ∧ (∀ s, |deriv Φ s| ≤ 1) ∧
      (∀ s, |s| ≤ 1 / ((n : ℝ) + 1) / 2 → deriv Φ s = 1) ∧
      (∀ s, 1 / ((n : ℝ) + 1) ≤ |s| → deriv Φ s = 0) :=
    fun n => exists_smooth_trunc (1 / ((n : ℝ) + 1)) (by positivity)
  choose Φ hΦ_smooth hΦ_zero hΦ_bdd hΦ'_bdd hΦ'_one hΦ'_vanish using hΦ
  set Dψ : E → ℝ := fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
  have hIBP : ∀ n, ∫ x, Φ n (v x) * Dψ x = -∫ x, (deriv (Φ n) (v x) * g x) * ψ x :=
    fun n => chain_rule_univ hv hg hw (hΦ_smooth n) (hΦ_zero n) (hΦ'_bdd n) ψ hψ hψ_cs
  have hDψ_cont : Continuous Dψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDψ_cs : HasCompactSupport Dψ := hψ_cs.fderiv_apply (𝕜 := ℝ) _
  have hDψ_int : Integrable Dψ := hDψ_cont.integrable_of_hasCompactSupport hDψ_cs
  obtain ⟨C, hC⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hψ_cs.norm
  have hBψ : ∀ x, ‖ψ x‖ ≤ C := fun x => hC (mem_range_self x)
  -- left-hand side tends to zero
  have hLHS : Tendsto (fun n : ℕ => ∫ x, Φ n (v x) * Dψ x) atTop (nhds 0) := by
    have hbound : ∀ n : ℕ, ‖∫ x, Φ n (v x) * Dψ x‖ ≤ 1 / ((n : ℝ) + 1) * ∫ x, ‖Dψ x‖ := by
      intro n
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hDψ_int.norm.const_mul _) (ae_of_all _ fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (Φ n (v x))]
      exact mul_le_mul_of_nonneg_right (hΦ_bdd n (v x)) (norm_nonneg _)
    have h1n : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * ∫ x, ‖Dψ x‖) atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (∫ x, ‖Dψ x‖)
    exact squeeze_zero_norm hbound h1n
  -- pointwise limit of `Φ_n'(v)`
  have hderiv_ptwise : ∀ x, Tendsto (fun n => deriv (Φ n) (v x)) atTop
      (nhds (if v x = 0 then 1 else 0)) := by
    intro x
    by_cases hvx : v x = 0
    · simp only [hvx, ite_true]
      apply tendsto_atTop_of_eventually_const (i₀ := 0)
      intro n _
      exact hΦ'_one n 0 (by rw [abs_zero]; positivity)
    · simp only [hvx, ite_false]
      have hvx_pos : 0 < |v x| := abs_pos.mpr hvx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |v x|)
      apply tendsto_atTop_of_eventually_const (i₀ := N)
      intro n hn
      apply hΦ'_vanish n (v x)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hn_pos]
      have hN' : 1 / |v x| < ↑n + 1 := by
        calc 1 / |v x| < ↑N := hN
          _ ≤ ↑n := by exact_mod_cast hn
          _ ≤ ↑n + 1 := le_add_of_nonneg_right (by positivity)
      linarith [(div_lt_iff₀ hvx_pos).mp hN']
  -- right-hand side: dominated convergence
  have hRHS : Tendsto (fun n => ∫ x, (deriv (Φ n) (v x) * g x) * ψ x) atTop
      (nhds (∫ x, h x * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * ‖g x‖)
      (fun n => (((hΦ_smooth n).continuous_deriv (by simp)).comp_aestronglyMeasurable
        hv.aestronglyMeasurable |>.mul hg.aestronglyMeasurable).mul
        hψ.continuous.aestronglyMeasurable)
      (hg.norm.const_mul C) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul, norm_mul, Real.norm_eq_abs (deriv (Φ n) (v x))]
      calc |deriv (Φ n) (v x)| * ‖g x‖ * ‖ψ x‖ ≤ 1 * ‖g x‖ * C := by
            gcongr
            · exact hΦ'_bdd n _
            · exact hBψ x
        _ = C * ‖g x‖ := by ring
    · have := ((hderiv_ptwise x).mul_const (g x)).mul_const (ψ x)
      convert this using 2
      by_cases hvx : v x = 0 <;> simp [hh_def, hvx]
  have hlim : ∫ x, h x * ψ x = 0 := by
    have h2 := hRHS.neg
    simp_rw [← hIBP] at h2
    have := tendsto_nhds_unique h2 hLHS
    linarith
  simpa [smul_eq_mul, mul_comm] using hlim

/-! ### Localization -/

/-- Local version for a measurable `u`: `u, g ∈ L¹_loc(Ω)` and `g = ∂ᵢ u` weakly on `Ω` imply
`g = 0` a.e. on `{u = 0} ∩ Ω`. -/
theorem ae_eq_zero_on_zeroSet_of_measurable {Ω : Set E} (hΩ : IsOpen Ω) {u g : E → ℝ}
    {i : Fin d} (hu : LocallyIntegrableOn u Ω) (hu_meas : Measurable u)
    (hg : LocallyIntegrableOn g Ω) (hw : HasWeakPartialDeriv i g u Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), u x = 0 → g x = 0 := by
  rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
  set S := {x | ¬(x ∈ Ω → u x = 0 → g x = 0)}
  apply measure_null_of_locally_null S
  intro x hxS
  have hxΩ : x ∈ Ω := by
    by_contra h
    exact hxS (fun h' => absurd h' h)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  -- cutoffs: `χ = 1` near `x`, `θ = 1` on a neighbourhood of `tsupport χ`
  let χ : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let θ : ContDiffBump x := ⟨3 * ε / 4, 13 * ε / 16, by positivity, by linarith⟩
  set K := closedBall x (ε / 2)
  set B := ball x (7 * ε / 8)
  set K' := closedBall x (7 * ε / 8)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hK'Ω : K' ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hball
  have hKK' : K ⊆ K' := closedBall_subset_closedBall (by linarith)
  have hKΩ : K ⊆ Ω := hKK'.trans hK'Ω
  have hBΩ : B ⊆ Ω := ball_subset_closedBall.trans hK'Ω
  have hKB : K ⊆ B := closedBall_subset_ball (by linarith)
  have hts : tsupport χ = K := χ.tsupport_eq
  have hχ0 : ∀ y ∉ K, χ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (by rwa [hts])
  have hDχ0 : ∀ y ∉ K, fderiv ℝ χ y = 0 := fun y hy =>
    Function.notMem_support.1 (fun h => hy (hts ▸ support_fderiv_subset ℝ h))
  have hχc : Continuous χ := χ.continuous
  have hDχc : Continuous fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1) :=
    ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  set v : E → ℝ := fun y => χ y * u y
  set gv : E → ℝ := fun y => χ y * g y + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * u y
  have huK : IntegrableOn u K := hu.integrableOn_compact_subset hKΩ hK
  have hgK : IntegrableOn g K := hg.integrableOn_compact_subset hKΩ hK
  have hv_int : Integrable v :=
    (huK.continuousOn_mul hχc.continuousOn hK).integrable_of_forall_notMem_eq_zero
      (fun y hy => by simp [hχ0 y hy])
  have hgv_int : Integrable gv :=
    ((hgK.continuousOn_mul hχc.continuousOn hK).add
      (huK.continuousOn_mul hDχc.continuousOn hK)).integrable_of_forall_notMem_eq_zero
      (fun y hy => by simp [hχ0 y hy, hDχ0 y hy])
  have hv_meas : Measurable v := hχc.measurable.mul hu_meas
  -- weak derivative of `v` on `B`, then on `ℝ^d`
  have hB : HasWeakPartialDeriv i gv v B := by
    have huB : LocallyIntegrable u (volume.restrict B) :=
      Integrable.locallyIntegrable
        ((hu.integrableOn_compact_subset hK'Ω hK').mono_set ball_subset_closedBall)
    have hgB : LocallyIntegrable g (volume.restrict B) :=
      Integrable.locallyIntegrable
        ((hg.integrableOn_compact_subset hK'Ω hK').mono_set ball_subset_closedBall)
    exact (hw.restrict isOpen_ball hBΩ).mul_smooth isOpen_ball χ.contDiff huB hgB
  have hw' : HasWeakPartialDeriv i gv v Set.univ := by
    intro φ hφ hφ_cs _
    simp only [Measure.restrict_univ]
    have hθ_sub : tsupport (θ : E → ℝ) ⊆ B := by
      rw [θ.tsupport_eq]; exact closedBall_subset_ball (by simp only [θ]; linarith)
    have hθφ_sub : tsupport (fun y => θ y * φ y) ⊆ B := tsupport_mul_subset_left.trans hθ_sub
    have h1 := hB (fun y => θ y * φ y) (θ.contDiff.mul hφ) θ.hasCompactSupport.mul_right
      hθφ_sub
    have e1 : ∀ y, v y * (fderiv ℝ φ y) (EuclideanSpace.single i 1) =
        v y * (fderiv ℝ (fun y => θ y * φ y) y) (EuclideanSpace.single i 1) := by
      intro y
      by_cases hy : y ∈ ball x (3 * ε / 4)
      · have : (fun y => θ y * φ y) =ᶠ[𝓝 y] φ := by
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz
          rw [θ.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
        rw [this.fderiv_eq]
      · have : y ∉ K := fun hyK => hy (closedBall_subset_ball (by linarith) hyK)
        simp [v, hχ0 y this]
    have e2 : ∀ y, gv y * φ y = gv y * (θ y * φ y) := by
      intro y
      by_cases hy : y ∈ K
      · rw [θ.one_of_mem_closedBall (closedBall_subset_closedBall (by simp only [θ]; linarith) hy),
          one_mul]
      · simp [gv, hχ0 y hy, hDχ0 y hy]
    have i1 : ∫ y in B, v y * (fderiv ℝ (fun y => θ y * φ y) y) (EuclideanSpace.single i 1) =
        ∫ y, v y * (fderiv ℝ (fun y => θ y * φ y) y) (EuclideanSpace.single i 1) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        simp [v, hχ0 y (fun h => hy (hKB h))])
    have i2 : ∫ y in B, gv y * (θ y * φ y) = ∫ y, gv y * (θ y * φ y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        simp [gv, hχ0 y (fun h => hy (hKB h)), hDχ0 y (fun h => hy (hKB h))])
    simp_rw [e1, e2, ← i1, ← i2]
    exact h1
  have hz := ae_eq_zero_on_zeroSet_univ hv_int hv_meas hgv_int hw'
  refine ⟨S ∩ ball x (ε / 4), inter_mem_nhdsWithin S (ball_mem_nhds x (by positivity)), ?_⟩
  refine measure_mono_null (fun y ⟨hyS, hyb⟩ => ?_) (ae_iff.1 hz)
  have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hyb)
  have hDχ1 : fderiv ℝ χ y = 0 := by
    have : (χ : E → ℝ) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hyb] with z hz
      exact χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    rw [this.fderiv_eq]
    exact fderiv_const_apply _
  simp only [S, mem_ofPred_eq, not_imp] at hyS
  obtain ⟨-, hu0, hg0⟩ := hyS
  simp only [mem_ofPred_eq, v, gv, hχ1, hDχ1, hu0, not_imp]
  simpa using hg0

/-- **Zero-set theorem for `W^{1,1}_loc`**: if `u, g ∈ L¹_loc(Ω)` and `g = ∂ᵢ u` weakly on the
open set `Ω`, then `g = 0` a.e. on `{u = 0}`. -/
theorem ae_eq_zero_on_zeroSet_of_locallyIntegrableOn {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} {i : Fin d} (hu : LocallyIntegrableOn u Ω) (hg : LocallyIntegrableOn g Ω)
    (hw : HasWeakPartialDeriv i g u Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), u x = 0 → g x = 0 := by
  have hm := hu.aestronglyMeasurable
  have hae : u =ᵐ[volume.restrict Ω] hm.mk u := hm.ae_eq_mk
  have hw' : HasWeakPartialDeriv i g (hm.mk u) Ω := by
    intro φ hφ hφ_cs hφ_sub
    rw [← hw φ hφ hφ_cs hφ_sub]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have h := ae_eq_zero_on_zeroSet_of_measurable hΩ (hu.congr hae)
    hm.stronglyMeasurable_mk.measurable hg hw'
  filter_upwards [hae, h] with x hx h' hu0
  exact h' (hx ▸ hu0)

end ZeroSetP

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Stampacchia's zero-set theorem for `W^{1,1}_loc`**: if `u` and all components of its weak
gradient `G` are locally integrable on the open set `Ω`, then each `Gᵢ` vanishes a.e. on
`{u = 0}`. -/
theorem weakGrad_ae_eq_zero_on_zeroSet_of_locallyIntegrableOn {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {G : E → E} (hu : LocallyIntegrableOn u Ω)
    (hG : HasWeakGrad G u Ω) (hGi : ∀ i, LocallyIntegrableOn (fun x => G x i) Ω) (i : Fin d) :
    ∀ᵐ x ∂(volume.restrict Ω), u x = 0 → G x i = 0 :=
  ZeroSetP.ae_eq_zero_on_zeroSet_of_locallyIntegrableOn hΩ hu (hGi i) (hG i)

/-- **Stampacchia's zero-set theorem for `W^{1,p}`, `1 ≤ p ≤ ∞`**: each component of the weak
gradient vanishes a.e. on the zero set of the function. -/
theorem weakGrad_ae_eq_zero_on_zeroSet_of_memLp {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {u : E → ℝ} {G : E → E}
    (hu : MemLp u p (volume.restrict Ω))
    (hG : HasWeakGrad G u Ω) (hGp : ∀ i, MemLp (fun x => G x i) p (volume.restrict Ω))
    (i : Fin d) :
    ∀ᵐ x ∂(volume.restrict Ω), u x = 0 → G x i = 0 :=
  weakGrad_ae_eq_zero_on_zeroSet_of_locallyIntegrableOn hΩ
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp)) hG
    (fun j => locallyIntegrableOn_of_locallyIntegrable_restrict ((hGp j).locallyIntegrable hp)) i

end Sobolev
