/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.WeightedPoincare
import Sobolev.MeyersSerrin

/-!
# Weighted Poincaré inequality for `W^{1,p}_loc`, `p ≥ 1`

Theorem 5.5 of Conti-Zwicknagl for `u ∈ W^{1,p}_loc(Ω)` with weak gradient `G`: from the `C¹`
version (`weighted_poincare`) by Meyers–Serrin approximation (`exists_contDiffOn_approx`), bounded
constants, a.e. convergence and Fatou. The integrability `u ∈ L^p(Ω)` is part of the conclusion.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Sobolev

open DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- A function a.e.-strongly measurable on every compact subset of an open set `Ω` is
a.e.-strongly measurable on `Ω`. -/
lemma aestronglyMeasurable_restrict_of_isCompact {F : Type*} [NormedAddCommGroup F] {Ω : Set E}
    (hΩ : IsOpen Ω) {f : E → F}
    (h : ∀ K, IsCompact K → K ⊆ Ω → AEStronglyMeasurable f (volume.restrict K)) :
    AEStronglyMeasurable f (volume.restrict Ω) := by
  obtain ⟨F, hFc, hFΩ, hFU, -⟩ := hΩ.exists_iUnion_isClosed
  have hU : Ω = ⋃ n : ℕ, ⋃ m : ℕ, F n ∩ closedBall (0 : E) m := by
    rw [← hFU]; ext x; simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, (exists_nat_ge ‖x‖).imp fun m hm => ⟨hn, hm⟩⟩
    · rintro ⟨n, m, hn, -⟩; exact ⟨n, hn⟩
  rw [hU, aestronglyMeasurable_iUnion_iff]; intro n
  rw [aestronglyMeasurable_iUnion_iff]; intro m
  exact h _ ((isCompact_closedBall 0 m).inter_left (hFc n)) (inter_subset_left.trans (hFΩ n))

omit [NeZero d] in
/-- `‖G‖ₑ` is a.e.-measurable if all components of `G` are. -/
lemma aemeasurable_enorm_of_components {μ : Measure E} {G : E → E}
    (hG : ∀ i, AEMeasurable (fun x => G x i) μ) : AEMeasurable (fun x => ‖G x‖ₑ) μ := by
  have : (fun x => ‖G x‖ₑ) = fun x => ENNReal.ofReal (√(∑ i, ‖G x i‖ ^ 2)) := by
    funext x; rw [← EuclideanSpace.norm_eq, ofReal_norm]
  rw [this]
  refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
  refine Real.continuous_sqrt.measurable.comp_aemeasurable ?_
  exact Finset.aemeasurable_fun_sum _ fun i _ => ((hG i).norm.pow_const 2)

omit [NeZero d] in
/-- Pointwise gradient comparison: `‖f‖ ≤ ‖g‖ + (d^{p-1} ∑ᵢ |f eᵢ - gᵢ|^p)^{1/p}`. -/
lemma enorm_le_add_partials {p : ℝ} (hp : 1 ≤ p) (f : E →L[ℝ] ℝ) (g : E) :
    ‖f‖ₑ ≤ ‖g‖ₑ + ((d : ℝ≥0∞) ^ (p - 1) *
      ∑ i : Fin d, ‖f (EuclideanSpace.single i 1) - g i‖ₑ ^ p) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have h1 : ‖f‖ₑ ≤ ‖innerSL ℝ g‖ₑ + ‖f - innerSL ℝ g‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
      (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_le_insert' _ _)
  have h2 : ‖innerSL ℝ g‖ₑ = ‖g‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]
  have h3 : ‖f - innerSL ℝ g‖ₑ ≤ ((d : ℝ≥0∞) ^ (p - 1) *
      ∑ i : Fin d, ‖f (EuclideanSpace.single i 1) - g i‖ₑ ^ p) ^ p⁻¹ := by
    rw [ENNReal.le_rpow_inv_iff hp0]
    refine (enorm_rpow_le_sum_single hp _).trans_eq ?_
    congr 2; funext i
    simp [EuclideanSpace.inner_single_right]
  calc ‖f‖ₑ ≤ _ := h1
    _ ≤ _ := by rw [h2]; gcongr

omit [NeZero d] in
/-- The distance to the boundary is at most the diameter. -/
lemma infDist_frontier_le_diam {L : ℝ≥0} {R : ℝ} {Ω : Set E} (hΩ : IsLipschitzSet L R Ω)
    {y : E} (hy : y ∈ Ω) : infDist y (frontier Ω) ≤ diam Ω := by
  rcases (frontier Ω).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h, infDist_empty]; exact diam_nonneg
  · rw [← diam_closure]
    exact (infDist_le_dist_of_mem hz).trans (dist_le_diam_of_mem hΩ.isBounded.closure
      (subset_closure hy) (frontier_subset_closure hz))

omit [NeZero d] in
lemma weightedPoincareConst_ne_top {p L R : ℝ} (hp : 1 ≤ p) :
    weightedPoincareConst d p L R ≠ ∞ := by
  have hp0 : 0 ≤ p := by linarith
  unfold weightedPoincareConst localConst boundaryConst
  have := c1_ne_top p hp
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))) ?_) ?_
  · refine ENNReal.add_ne_top.2
      ⟨ENNReal.rpow_ne_top_of_nonneg hp0 (by simp [ENNReal.mul_eq_top]), ?_⟩
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) this) ?_)
      (ENNReal.rpow_ne_top_of_nonneg hp0 (by simp))
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.rpow_ne_top_of_nonneg hp0 (by simp [ENNReal.mul_eq_top]), by simp⟩
  · refine ENNReal.add_ne_top.2 ⟨by simp, ?_⟩
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 (by simp))
      (by simp)) (ENNReal.rpow_ne_top_of_nonneg hp0 (by simp))

lemma weightedPoincareConst_ne_zero {p L R : ℝ} (hp : 1 ≤ p) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    weightedPoincareConst d p L R ≠ 0 := by
  have hp0 : 0 < p := by linarith
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  unfold weightedPoincareConst localConst coverCount
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  · exact (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  · refine (lt_of_lt_of_le ?_ le_self_add).ne'
    exact ENNReal.rpow_pos (by rw [ENNReal.ofReal_pos]; linarith) ENNReal.ofReal_ne_top
  · exact (lt_of_lt_of_le one_pos le_self_add).ne'


/-- **Weighted Poincaré inequality** for `W^{1,p}_loc(Ω)`, `1 ≤ p`. -/
theorem weighted_poincare_sobolev {Ω : Set E} {L : ℝ≥0} {R : ℝ}
    (hΩ : IsLipschitzSet L R Ω) (hconn : IsPreconnected Ω) {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} {G : E → E}
    (hu : ∀ K, IsCompact K → K ⊆ Ω → MemLp u (ENNReal.ofReal p) (volume.restrict K))
    (hG : ∀ K, IsCompact K → K ⊆ Ω → ∀ i,
      MemLp (fun x => G x i) (ENNReal.ofReal p) (volume.restrict K))
    (hw : HasWeakGrad G u Ω) :
    ∃ α : ℝ, ∫⁻ y in Ω, ‖u y - α‖ₑ ^ p ≤ weightedPoincareConst d p (max L 1) R *
      ∫⁻ y in Ω, ENNReal.ofReal (infDist y (frontier Ω)) ^ p * ‖G y‖ₑ ^ p := by
  set C := weightedPoincareConst d p (max L 1) R with hCdef
  set w : E → ℝ≥0∞ := fun y => ENNReal.ofReal (infDist y (frontier Ω)) with hwdef
  set WG := ∫⁻ y in Ω, w y ^ p * ‖G y‖ₑ ^ p with hWG
  have hp1 : 1 ≤ p := hp
  have hp0 : 0 < p := by linarith
  have hΩo := hΩ.isOpen
  have hΩm := hΩo.measurableSet
  rcases Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp [hempty]⟩
  have hCtop : C ≠ ∞ := weightedPoincareConst_ne_top hp1
  by_cases hWGtop : WG = ∞
  · refine ⟨0, ?_⟩
    have hR : 0 ≤ R := by
      obtain ⟨-, ε, hε, hd, -⟩ := hΩ
      have := hd x₀ hx₀ x₀ hx₀
      rw [dist_self] at this
      exact (pos_of_mul_pos_left this hε.le).le
    have hC0 : C ≠ 0 := weightedPoincareConst_ne_zero hp1 (by positivity) hR
    rw [hWGtop, ENNReal.mul_top hC0]; exact le_top
  -- measurability
  have huM : AEMeasurable u (volume.restrict Ω) :=
    (aestronglyMeasurable_restrict_of_isCompact hΩo fun K hK hKΩ =>
      (hu K hK hKΩ).aestronglyMeasurable).aemeasurable
  have hGiM : ∀ i, AEMeasurable (fun x => G x i) (volume.restrict Ω) := fun i =>
    (aestronglyMeasurable_restrict_of_isCompact hΩo fun K hK hKΩ =>
      (hG K hK hKΩ i).aestronglyMeasurable).aemeasurable
  have hGM : AEMeasurable (fun x => ‖G x‖ₑ) (volume.restrict Ω) :=
    aemeasurable_enorm_of_components hGiM
  have hwM : AEMeasurable w (volume.restrict Ω) :=
    (ENNReal.measurable_ofReal.comp (continuous_infDist_pt _).measurable).aemeasurable
  -- approximations
  have hη : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k => ENNReal.pow_pos (by simp) k
  choose v hvC hvu hvG using fun k : ℕ => exists_contDiffOn_approx hΩo hp hu hG hw (hη k)
  have hvC1 : ∀ k, ContDiffOn ℝ 1 (v k) Ω := fun k => (hvC k).of_le (by exact_mod_cast le_top)
  choose α hα using fun k => weighted_poincare hΩ hconn hp1 (hvC1 k)
  have hvM : ∀ k, AEMeasurable (v k) (volume.restrict Ω) := fun k =>
    (hvC k).continuousOn.aemeasurable hΩm
  have hdvM : ∀ k i, AEMeasurable (fun x => fderiv ℝ (v k) x (EuclideanSpace.single i 1))
      (volume.restrict Ω) := fun k i =>
    (((hvC1 k).continuousOn_fderiv_of_isOpen hΩo le_rfl).clm_apply continuousOn_const).aemeasurable
      hΩm
  -- energy
  set D := ENNReal.ofReal (diam Ω) with hD
  have hwD : ∀ y ∈ Ω, w y ≤ D := fun y hy =>
    ENNReal.ofReal_le_ofReal (infDist_frontier_le_diam hΩ hy)
  set g : ℕ → E → ℝ≥0∞ := fun k x => D * ((d : ℝ≥0∞) ^ (p - 1) *
      ∑ i : Fin d, ‖fderiv ℝ (v k) x (EuclideanSpace.single i 1) - G x i‖ₑ ^ p) ^ p⁻¹ with hgdef
  set e : ℕ → ℝ≥0∞ := fun k => ∫⁻ x in Ω, g k x ^ p with hedef
  set K : ℝ≥0∞ := D ^ p * (d : ℝ≥0∞) ^ (p - 1) * d with hK
  have hDp : D ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hdp : (d : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hKtop : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hDp hdp) (by simp)
  have he : ∀ k, e k ≤ K * 2⁻¹ ^ k := by
    intro k
    have hpt : ∀ x, g k x ^ p = D ^ p * ((d : ℝ≥0∞) ^ (p - 1) *
        ∑ i : Fin d, ‖fderiv ℝ (v k) x (EuclideanSpace.single i 1) - G x i‖ₑ ^ p) := by
      intro x
      simp only [hgdef]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.rpow_inv_rpow hp0.ne']
    simp only [hedef, hpt]
    rw [lintegral_const_mul' _ _ hDp, lintegral_const_mul' _ _ hdp,
      lintegral_finsetSum' (f := fun i x =>
        ‖fderiv ℝ (v k) x (EuclideanSpace.single i 1) - G x i‖ₑ ^ p) _
        fun i _ => (((hdvM k i).sub (hGiM i)).eNorm.pow_const p)]
    rw [hK, mul_assoc, mul_assoc]
    gcongr
    calc ∑ i : Fin d, ∫⁻ x in Ω, ‖fderiv ℝ (v k) x (EuclideanSpace.single i 1) - G x i‖ₑ ^ p
        ≤ ∑ _i : Fin d, (2⁻¹ : ℝ≥0∞) ^ k := Finset.sum_le_sum fun i _ => (hvG k i).le
      _ = _ := by simp
  set Wv : ℕ → ℝ≥0∞ := fun k => ∫⁻ y in Ω, w y ^ p * ‖fderiv ℝ (v k) y‖ₑ ^ p with hWv
  set B : ℕ → ℝ≥0∞ := fun k => (WG ^ p⁻¹ + e k ^ p⁻¹) ^ p with hB
  have hgM : ∀ k, AEMeasurable (g k) (volume.restrict Ω) := fun k =>
    (((Finset.aemeasurable_fun_sum _ fun i _ =>
      (((hdvM k i).sub (hGiM i)).eNorm.pow_const p)).const_mul _).pow_const _).const_mul _
  have hWvB : ∀ k, Wv k ≤ B k := by
    intro k
    have h1 : Wv k ≤ ∫⁻ y in Ω, ((w * fun x => ‖G x‖ₑ) + g k) y ^ p := by
      refine setLIntegral_mono' hΩm fun y hy => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      gcongr
      simp only [Pi.add_apply, Pi.mul_apply, hgdef]
      calc w y * ‖fderiv ℝ (v k) y‖ₑ
          ≤ w y * (‖G y‖ₑ + ((d : ℝ≥0∞) ^ (p - 1) * ∑ i : Fin d,
              ‖fderiv ℝ (v k) y (EuclideanSpace.single i 1) - G y i‖ₑ ^ p) ^ p⁻¹) := by
            gcongr; exact enorm_le_add_partials hp1 _ _
        _ ≤ _ := by rw [mul_add]; gcongr; exact hwD y hy
    have h2 := ENNReal.lintegral_Lp_add_le (hwM.mul hGM) (hgM k) hp1
    have h3 : ∫⁻ y in Ω, (w * fun x => ‖G x‖ₑ) y ^ p = WG := by
      simp only [hWG]
      refine lintegral_congr fun y => ?_
      rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [h3, one_div] at h2
    calc Wv k ≤ _ := h1
      _ = ((∫⁻ y in Ω, ((w * fun x => ‖G x‖ₑ) + g k) y ^ p) ^ p⁻¹) ^ p :=
          (ENNReal.rpow_inv_rpow hp0.ne' _).symm
      _ ≤ B k := ENNReal.rpow_le_rpow h2 hp0.le
  -- convergence of the energy bound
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
  set Bmax := (WG ^ p⁻¹ + K ^ p⁻¹) ^ p with hBmaxdef
  have hBmax : ∀ k, B k ≤ Bmax := fun k => by
    simp only [hB, hBmaxdef]
    gcongr
    exact (he k).trans (mul_le_of_le_one_right' (pow_le_one₀ (zero_le) (by norm_num)))
  have hBmaxtop : Bmax ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) hWGtop,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hKtop⟩)
  -- boundedness of the constants
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀
  set S := closedBall x₀ (r / 2) with hSdef
  have hS : S ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hS0 : volume S ≠ 0 := (measure_closedBall_pos _ _ (half_pos hr)).ne'
  have hStop : volume S ≠ ∞ := measure_closedBall_lt_top.ne
  set U := ∫⁻ x in S, ‖u x‖ₑ ^ p with hUdef
  have hUtop : U ≠ ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top
      (hu S (isCompact_closedBall _ _) hS).eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at this
    exact this.ne
  have hμS : volume.restrict S ≤ volume.restrict Ω := Measure.restrict_mono hS le_rfl
  have h2p : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hvS : ∀ k, ∫⁻ x in S, ‖v k x - 0‖ₑ ^ p ≤ 2 ^ (p - 1) * (1 + U) := by
    intro k
    calc ∫⁻ x in S, ‖v k x - 0‖ₑ ^ p
        ≤ ∫⁻ x in S, 2 ^ (p - 1) * (‖v k x - u x‖ₑ ^ p + ‖u x‖ₑ ^ p) := by
          refine lintegral_mono fun x => ?_
          calc ‖v k x - 0‖ₑ ^ p ≤ (‖v k x - u x‖ₑ + ‖u x‖ₑ) ^ p := by
                gcongr
                calc ‖v k x - 0‖ₑ = ‖(v k x - u x) + u x‖ₑ := by ring_nf
                  _ ≤ _ := eNorm_add_le _ _
            _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1
      _ = 2 ^ (p - 1) * ((∫⁻ x in S, ‖v k x - u x‖ₑ ^ p) + U) := by
          rw [lintegral_const_mul' _ _ h2p,
            lintegral_add_left' (f := fun x => ‖v k x - u x‖ₑ ^ p)
              ((((hvM k).sub huM).mono_measure hμS).eNorm.pow_const p)]
      _ ≤ 2 ^ (p - 1) * (1 + U) := by
          gcongr 2 ^ (p - 1) * (?_ + U)
          calc ∫⁻ x in S, ‖v k x - u x‖ₑ ^ p ≤ ∫⁻ x in Ω, ‖v k x - u x‖ₑ ^ p :=
                lintegral_mono_set hS
            _ ≤ 2⁻¹ ^ k := (hvu k).le
            _ ≤ 1 := pow_le_one₀ (zero_le) (by norm_num)
  set M := 2 ^ (p - 1) * (C * Bmax + 2 ^ (p - 1) * (1 + U)) with hMdef
  have hMtop : M ≠ ∞ := ENNReal.mul_ne_top h2p (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hCtop hBmaxtop, ENNReal.mul_ne_top h2p (by simp [hUtop])⟩)
  have hαM : ∀ k, volume S * ‖α k - 0‖ₑ ^ p ≤ M := by
    intro k
    refine (measure_mul_enorm_sub_le S ((hvM k).mono_measure hμS) (α k) 0 hp1).trans ?_
    rw [hMdef]
    gcongr
    · calc ∫⁻ y in S, ‖v k y - α k‖ₑ ^ p ≤ ∫⁻ y in Ω, ‖v k y - α k‖ₑ ^ p := lintegral_mono_set hS
        _ ≤ C * Wv k := hα k
        _ ≤ C * Bmax := by gcongr; exact (hWvB k).trans (hBmax k)
    · exact hvS k
  set N := (M / volume S) ^ p⁻¹ with hNdef
  have hNtop : N ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.div_ne_top hMtop hS0)
  have hαb : ∀ k, α k ∈ closedBall (0 : ℝ) N.toReal := by
    intro k
    have h1 : ‖α k‖ₑ ≤ N := by
      rw [hNdef, ENNReal.le_rpow_inv_iff hp0, ENNReal.le_div_iff_mul_le (Or.inl hS0) (Or.inl hStop),
        mul_comm]
      simpa using hαM k
    rw [mem_closedBall_zero_iff, ← toReal_eNorm]
    exact ENNReal.toReal_mono hNtop h1
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hαb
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
  refine ⟨a, ?_⟩
  have hlimB : Tendsto (fun n => C * B (φ n)) atTop (𝓝 (C * WG)) :=
    ENNReal.Tendsto.const_mul (hBlim.comp hφ.tendsto_atTop) (Or.inr hCtop)
  calc ∫⁻ y in Ω, ‖u y - a‖ₑ ^ p
      = ∫⁻ y in Ω, liminf (fun n => ‖v (φ n) y - α (φ n)‖ₑ ^ p) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x hx
        have : Tendsto (fun n => ‖v (φ n) x - α (φ n)‖ₑ ^ p) atTop (𝓝 (‖u x - a‖ₑ ^ p)) :=
          ((ENNReal.continuous_rpow_const).tendsto _).comp
            ((continuous_eNorm.tendsto _).comp ((hx.comp hφ.tendsto_atTop).sub hlim))
        exact this.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ y in Ω, ‖v (φ n) y - α (φ n)‖ₑ ^ p) atTop :=
        lintegral_liminf_le' fun n => ((hvM (φ n)).sub_const _).eNorm.pow_const p
    _ ≤ liminf (fun n => C * B (φ n)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n =>
          (hα (φ n)).trans (by gcongr; exact hWvB (φ n)))
    _ = C * WG := hlimB.liminf_eq

/-- **Poincaré inequality** for `W^{1,p}_loc(Ω)`, `1 ≤ p`. -/
theorem poincare_lipschitzSet_sobolev {Ω : Set E} {L : ℝ≥0} {R : ℝ}
    (hΩ : IsLipschitzSet L R Ω) (hconn : IsPreconnected Ω) {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} {G : E → E}
    (hu : ∀ K, IsCompact K → K ⊆ Ω → MemLp u (ENNReal.ofReal p) (volume.restrict K))
    (hG : ∀ K, IsCompact K → K ⊆ Ω → ∀ i,
      MemLp (fun x => G x i) (ENNReal.ofReal p) (volume.restrict K))
    (hw : HasWeakGrad G u Ω) :
    ∃ α : ℝ, ∫⁻ y in Ω, ‖u y - α‖ₑ ^ p ≤ weightedPoincareConst d p (max L 1) R *
      ENNReal.ofReal (diam Ω) ^ p * ∫⁻ y in Ω, ‖G y‖ₑ ^ p := by
  obtain ⟨α, hα⟩ := weighted_poincare_sobolev hΩ hconn hp hu hG hw
  refine ⟨α, hα.trans ?_⟩
  rw [mul_assoc, ← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
  gcongr _ * ?_
  refine setLIntegral_mono' hΩ.isOpen.measurableSet fun y hy => ?_
  gcongr
  exact infDist_frontier_le_diam hΩ hy

end Sobolev
