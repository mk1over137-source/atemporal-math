-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.PoincareBox
import Sobolev.MeyersSerrin
import Sobolev.WeightedPoincareSobolev

/-!
# Poincaré inequality on boxes for `W^{1,p}`, `p ≥ 1`

Extension of `poincare_box_mean` (for `C¹` functions) to Sobolev functions on a box, by
Meyers–Serrin approximation (`exists_contDiffOn_approx`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Sobolev

open DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Mean-value Poincaré inequality on a box for `W^{1,p}`, `p ≥ 1` (constant `2^p (dL)^p`). -/
theorem poincare_box_mean_sobolev {a b : E} (hab : ∀ i, a i < b i) {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} {G : E → E}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (Box a b)))
    (hG : ∀ i, MemLp (fun x => G x i) (ENNReal.ofReal p) (volume.restrict (Box a b)))
    (hw : HasWeakGrad G u (Box a b)) {L : ℝ} (hL : ∀ i, b i - a i ≤ L) :
    ∫⁻ x in Box a b, ‖u x - ⨍ y in Box a b, u y‖ₑ ^ p ≤
      2 ^ p * (ENNReal.ofReal (d * L) ^ p * ∫⁻ x in Box a b, ‖G x‖ₑ ^ p) := by
  set Ω := Box a b with hΩdef
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_Box a b
  have hp1 : 1 ≤ p := hp
  have hp0 : 0 < p := by linarith
  have hΩo : IsOpen Ω := isOpen_Box a b
  have hΩm : MeasurableSet Ω := measurableSet_Box a b
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have huM : AEMeasurable u (volume.restrict Ω) := hu.aestronglyMeasurable.aemeasurable
  have hGiM : ∀ i, AEMeasurable (fun x => G x i) (volume.restrict Ω) := fun i =>
    (hG i).aestronglyMeasurable.aemeasurable
  have hGM : AEMeasurable (fun x => ‖G x‖ₑ) (volume.restrict Ω) :=
    aemeasurable_enorm_of_components hGiM
  -- approximations
  have hη : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k => ENNReal.pow_pos (by simp) k
  choose v hvC hvu hvG using fun k : ℕ => exists_contDiffOn_approx hΩo hp
    (fun K _ hK => hu.mono_measure (Measure.restrict_mono hK le_rfl))
    (fun K _ hK i => (hG i).mono_measure (Measure.restrict_mono hK le_rfl)) hw (hη k)
  have hvC1 : ∀ k, ContDiffOn ℝ 1 (v k) Ω := fun k => (hvC k).of_le (by exact_mod_cast le_top)
  have hvM : ∀ k, AEMeasurable (v k) (volume.restrict Ω) := fun k =>
    (hvC k).continuousOn.aemeasurable hΩm
  have hdvM : ∀ k i, AEMeasurable (fun x => fderiv ℝ (v k) x (EuclideanSpace.single i 1))
      (volume.restrict Ω) := fun k i =>
    (((hvC1 k).continuousOn_fderiv_of_isOpen hΩo le_rfl).clm_apply continuousOn_const).aemeasurable
      hΩm
  -- energy
  set g : ℕ → E → ℝ≥0∞ := fun k x => ((d : ℝ≥0∞) ^ (p - 1) *
      ∑ i : Fin d, ‖fderiv ℝ (v k) x (EuclideanSpace.single i 1) - G x i‖ₑ ^ p) ^ p⁻¹ with hgdef
  set e : ℕ → ℝ≥0∞ := fun k => ∫⁻ x in Ω, g k x ^ p with hedef
  set K : ℝ≥0∞ := (d : ℝ≥0∞) ^ (p - 1) * d with hK
  have hdp : (d : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hKtop : K ≠ ∞ := ENNReal.mul_ne_top hdp (by simp)
  have he : ∀ k, e k ≤ K * 2⁻¹ ^ k := by
    intro k
    have hpt : ∀ x, g k x ^ p = (d : ℝ≥0∞) ^ (p - 1) *
        ∑ i : Fin d, ‖fderiv ℝ (v k) x (EuclideanSpace.single i 1) - G x i‖ₑ ^ p := by
      intro x
      simp only [hgdef]
      rw [ENNReal.rpow_inv_rpow hp0.ne']
    simp only [hedef, hpt]
    rw [lintegral_const_mul' _ _ hdp,
      lintegral_finsetSum' (f := fun i x =>
        ‖fderiv ℝ (v k) x (EuclideanSpace.single i 1) - G x i‖ₑ ^ p) _
        fun i _ => (((hdvM k i).sub (hGiM i)).eNorm.pow_const p)]
    rw [hK, mul_assoc]
    gcongr
    calc ∑ i : Fin d, ∫⁻ x in Ω, ‖fderiv ℝ (v k) x (EuclideanSpace.single i 1) - G x i‖ₑ ^ p
        ≤ ∑ _i : Fin d, (2⁻¹ : ℝ≥0∞) ^ k := Finset.sum_le_sum fun i _ => (hvG k i).le
      _ = _ := by simp
  set WG := ∫⁻ y in Ω, ‖G y‖ₑ ^ p with hWG
  set Wv : ℕ → ℝ≥0∞ := fun k => ∫⁻ y in Ω, ‖fderiv ℝ (v k) y‖ₑ ^ p with hWv
  set B : ℕ → ℝ≥0∞ := fun k => (WG ^ p⁻¹ + e k ^ p⁻¹) ^ p with hB
  have hgM : ∀ k, AEMeasurable (g k) (volume.restrict Ω) := fun k =>
    ((Finset.aemeasurable_fun_sum _ fun i _ =>
      (((hdvM k i).sub (hGiM i)).eNorm.pow_const p)).const_mul _).pow_const _
  have hWvB : ∀ k, Wv k ≤ B k := by
    intro k
    have h1 : Wv k ≤ ∫⁻ y in Ω, ((fun x => ‖G x‖ₑ) + g k) y ^ p := by
      refine setLIntegral_mono' hΩm fun y _ => ?_
      gcongr
      exact enorm_le_add_partials hp1 _ _
    have h2 := ENNReal.lintegral_Lp_add_le hGM (hgM k) hp1
    rw [one_div] at h2
    calc Wv k ≤ _ := h1
      _ = ((∫⁻ y in Ω, ((fun x => ‖G x‖ₑ) + g k) y ^ p) ^ p⁻¹) ^ p :=
          (ENNReal.rpow_inv_rpow hp0.ne' _).symm
      _ ≤ B k := ENNReal.rpow_le_rpow h2 hp0.le
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) (Or.inr hKtop)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun k => zero_le) he
  have hBlim : Tendsto B atTop (𝓝 WG) := by
    have h1 : Tendsto (fun k => e k ^ p⁻¹) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0).comp he0
      rwa [ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)] at this
    have h2 := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
      ((tendsto_const_nhds (x := WG ^ p⁻¹)).add h1)
    rwa [add_zero, ENNReal.rpow_inv_rpow hp0.ne'] at h2
  -- convergence of the averages
  have hvuL : ∀ k, MemLp (v k - u) (ENNReal.ofReal p) (volume.restrict Ω) := by
    intro k
    have hm := ((hvM k).sub huM).aestronglyMeasurable
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by simpa using hp0)
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp0.le]
    exact (hvu k).trans_le (pow_le_one₀ zero_le (by norm_num)) |>.trans ENNReal.one_lt_top
  have hvI : ∀ k, Integrable (v k) (volume.restrict Ω) := fun k =>
    (((hvuL k).integrable hq1).add (hu.integrable hq1)).congr
      (Eventually.of_forall fun x => by simp)
  have hL1 : Tendsto (fun k => eLpNorm (v k - u) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
    set c := (volume.restrict Ω) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal)
    have hc : c ≠ ∞ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
      rw [ENNReal.toReal_ofReal hp0.le]
      simp only [ENNReal.toReal_one, div_one, sub_nonneg]
      exact div_le_one_of_le₀ hp1 hp0.le
    have hbd : ∀ k, eLpNorm (v k - u) 1 (volume.restrict Ω) ≤ (2⁻¹ ^ k) ^ p⁻¹ * c := by
      intro k
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1
        ((hvM k).sub huM).aestronglyMeasurable).trans ?_
      gcongr ?_ * c
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
        ((hvM k).sub huM).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le, one_div]
      exact ENNReal.rpow_le_rpow (hvu k).le (by positivity)
    have h0 : Tendsto (fun k : ℕ => ((2⁻¹ : ℝ≥0∞) ^ k) ^ p⁻¹ * c) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0).comp
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
      rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)] at this
      simpa using ENNReal.Tendsto.mul_const this (Or.inr hc)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k => zero_le) hbd
  have hint := tendsto_integral_of_L1' u (Eventually.of_forall hvI) hL1
  set α : ℕ → ℝ := fun k => ⨍ y in Ω, v k y with hα
  have hαlim : Tendsto α atTop (𝓝 (⨍ y in Ω, u y)) := by
    simp only [hα, average_eq]
    exact hint.const_smul _
  -- a.e. convergence
  have hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun k => v k x) atTop (𝓝 (u x)) := by
    have hm : ∀ k, AEMeasurable (fun x => ‖v k x - u x‖ₑ ^ p) (volume.restrict Ω) := fun k =>
      ((hvM k).sub huM).eNorm.pow_const p
    have hint : ∫⁻ x in Ω, ∑' k, ‖v k x - u x‖ₑ ^ p ≠ ∞ := by
      rw [lintegral_tsum hm]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k => (hvu k).le)
      rw [ENNReal.tsum_geometric]
      simp
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hint] with x hx
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    have h2 : Tendsto (fun k => ‖v k x - u x‖ₑ) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0).comp h1
      rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)] at this
      refine this.congr fun k => ?_
      simp [Function.comp, ENNReal.rpow_rpow_inv hp0.ne']
    have h3 : Tendsto (fun k => ‖v k x - u x‖) atTop (𝓝 0) := by
      have := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h2
      simpa [Function.comp_def] using this
    exact tendsto_iff_norm_sub_tendsto_zero.2 h3
  -- Fatou
  have h2p : (2 : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp)
  have hDp : ENNReal.ofReal (d * L) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hlimB : Tendsto (fun k => 2 ^ p * (ENNReal.ofReal (d * L) ^ p * B k)) atTop
      (𝓝 (2 ^ p * (ENNReal.ofReal (d * L) ^ p * WG))) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hBlim (Or.inr hDp)) (Or.inr h2p)
  calc ∫⁻ y in Ω, ‖u y - ⨍ y in Ω, u y‖ₑ ^ p
      = ∫⁻ y in Ω, liminf (fun k => ‖v k y - α k‖ₑ ^ p) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x hx
        have : Tendsto (fun k => ‖v k x - α k‖ₑ ^ p) atTop
            (𝓝 (‖u x - ⨍ y in Ω, u y‖ₑ ^ p)) :=
          ((ENNReal.continuous_rpow_const).tendsto _).comp
            ((continuous_eNorm.tendsto _).comp (hx.sub hαlim))
        exact this.liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ y in Ω, ‖v k y - α k‖ₑ ^ p) atTop :=
        lintegral_liminf_le' fun k => ((hvM k).sub_const _).eNorm.pow_const p
    _ ≤ liminf (fun k => 2 ^ p * (ENNReal.ofReal (d * L) ^ p * B k)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k =>
          (poincare_box_mean hab (hvC1 k) hp1 hL).trans (by gcongr; exact hWvB k))
    _ = _ := hlimB.liminf_eq

omit [NeZero d] in
/-- Volume of an open box. -/
lemma volume_Box (a b : E) : volume (Box a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  have h := lintegral_Box_eq a b (fun _ => 1)
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  rw [h, Measure.pi_univ]
  simp

omit [NeZero d] in
/-- The intersection of two open boxes is the box with corners `max` and `min`. -/
lemma Box_inter (a b a' b' : E) :
    Box a b ∩ Box a' b' =
      Box (WithLp.toLp 2 fun i => max (a i) (a' i)) (WithLp.toLp 2 fun i => min (b i) (b' i)) := by
  ext x
  simp only [Box, mem_inter_iff, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨h, h'⟩ i; exact ⟨⟨(h i).1, (h' i).1⟩, (h i).2, (h' i).2⟩
  · intro h; exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩

end Sobolev
