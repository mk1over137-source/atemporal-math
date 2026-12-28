/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.WeightedPoincareSobolev

/-!
# Vector-valued weighted Poincaré inequality

Theorem 5.5 of Conti-Zwicknagl for `u : Ω → ℝ^k` (`k = card ι`), componentwise from the scalar
versions `weighted_poincare` (`C¹`) and `weighted_poincare_sobolev` (`W^{1,p}_loc`, `p ≥ 1`), with
`|v|^p ≤ k^{p-1} ∑ᵢ |vᵢ|^p`. The constant gets an extra factor `k^p` (`C¹`, operator norm of `Du`)
resp. `k^{p-1}` (Sobolev, sum over the component gradients).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open MeasureTheory Metric Set Function
open scoped ENNReal NNReal

namespace Sobolev

open DeGiorgi

variable {d : ℕ} {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `‖v‖^p ≤ k^{p-1} ∑ᵢ |vᵢ|^p` in `ℝ^k`. -/
lemma enorm_rpow_le_card_mul_sum {p : ℝ} (hp : 1 ≤ p) (v : EuclideanSpace ℝ ι) :
    ‖v‖ₑ ^ p ≤ (Fintype.card ι : ℝ≥0∞) ^ (p - 1) * ∑ i, ‖v i‖ₑ ^ p := by
  classical
  have h1 : ‖v‖ₑ ≤ ∑ i, ‖v i‖ₑ := by
    have : v = ∑ i, EuclideanSpace.single i (v i) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [this]
    refine (eNorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    simp [← ofReal_norm]
  calc ‖v‖ₑ ^ p ≤ (∑ i, ‖v i‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 (by linarith)
    _ ≤ _ := by
      simpa using
        ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset ι) (fun i => ‖v i‖ₑ) hp

/-- Assembly of componentwise estimates. -/
lemma lintegral_vector_le_of_components {μ : Measure E} {p : ℝ} (hp : 1 ≤ p)
    {u : E → EuclideanSpace ℝ ι} (hmeas : ∀ i, AEMeasurable (fun y => u y i) μ)
    (α : ι → ℝ) (C : ℝ≥0∞) (W : ι → ℝ≥0∞)
    (h : ∀ i, ∫⁻ y, ‖u y i - α i‖ₑ ^ p ∂μ ≤ C * W i) :
    ∫⁻ y, ‖u y - WithLp.toLp 2 α‖ₑ ^ p ∂μ ≤
      (Fintype.card ι : ℝ≥0∞) ^ (p - 1) * C * ∑ i, W i := by
  have hp0 : 0 ≤ p := by linarith
  calc ∫⁻ y, ‖u y - WithLp.toLp 2 α‖ₑ ^ p ∂μ
      ≤ ∫⁻ y, (Fintype.card ι : ℝ≥0∞) ^ (p - 1) * ∑ i, ‖u y i - α i‖ₑ ^ p ∂μ :=
        lintegral_mono fun y => by
          simpa using enorm_rpow_le_card_mul_sum hp (u y - WithLp.toLp 2 α)
    _ = (Fintype.card ι : ℝ≥0∞) ^ (p - 1) * ∑ i, ∫⁻ y, ‖u y i - α i‖ₑ ^ p ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          (ENNReal.natCast_ne_top _)), lintegral_finsetSum']
        intro i _
        exact (((hmeas i).sub_const _).eNorm).pow_const _
    _ ≤ (Fintype.card ι : ℝ≥0∞) ^ (p - 1) * ∑ i, C * W i := by gcongr with i; exact h i
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

variable [NeZero d]

/-- **Weighted Poincaré inequality**, vector-valued, `C¹` version. -/
theorem weighted_poincare_vector {Ω : Set E} {L : ℝ≥0} {R : ℝ}
    (hΩ : IsLipschitzSet L R Ω) (hconn : IsPreconnected Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : E → EuclideanSpace ℝ ι} (hu : ContDiffOn ℝ 1 u Ω) :
    ∃ a : EuclideanSpace ℝ ι, ∫⁻ y in Ω, ‖u y - a‖ₑ ^ p ≤
      (Fintype.card ι : ℝ≥0∞) ^ p * weightedPoincareConst d p (max L 1) R *
        ∫⁻ y in Ω, ENNReal.ofReal (infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  set W := ∫⁻ y in Ω, ENNReal.ofReal (infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p
  have hcomp : ∀ i, ∃ α : ℝ, ∫⁻ y in Ω, ‖u y i - α‖ₑ ^ p ≤
      weightedPoincareConst d p (max L 1) R * W := by
    intro i
    let π : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    have hui : ContDiffOn ℝ 1 (fun y => u y i) Ω := π.contDiff.comp_contDiffOn hu
    obtain ⟨α, hα⟩ := weighted_poincare hΩ hconn hp hui
    refine ⟨α, hα.trans ?_⟩
    gcongr
    refine setLIntegral_mono' hΩ.1.measurableSet fun y hy => ?_
    have hd : HasFDerivAt u (fderiv ℝ u y) y :=
      ((hu.differentiableOn one_ne_zero y hy).differentiableAt (hΩ.1.mem_nhds hy)).hasFDerivAt
    have : fderiv ℝ (fun y => u y i) y = π.comp (fderiv ℝ u y) :=
      (π.hasFDerivAt.comp y hd).fderiv
    rw [this]
    gcongr
    have hπ : ‖π‖ ≤ 1 :=
      π.opNorm_le_bound zero_le_one fun v => by simpa [π] using PiLp.norm_apply_le v i
    have hn : ‖π.comp (fderiv ℝ u y)‖ ≤ ‖fderiv ℝ u y‖ :=
      (π.opNorm_comp_le _).trans (by nlinarith [norm_nonneg (fderiv ℝ u y), norm_nonneg π])
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hn
  choose α hα using hcomp
  refine ⟨WithLp.toLp 2 α, ?_⟩
  have hmeas : ∀ i, AEMeasurable (fun y => u y i) (volume.restrict Ω) := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.comp_continuousOn
      hu.continuousOn).aemeasurable hΩ.1.measurableSet
  refine (lintegral_vector_le_of_components hp hmeas α _ (fun _ => W) hα).trans (le_of_eq ?_)
  have hk : (Fintype.card ι : ℝ≥0∞) ^ (p - 1) * (Fintype.card ι : ℝ≥0∞) =
      (Fintype.card ι : ℝ≥0∞) ^ p := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · rcases eq_or_lt_of_le hp with rfl | hp1
      · simp
      · simp [h0, ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < p - 1),
          ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < p)]
    · have := ENNReal.rpow_add (p - 1) 1 (x := (Fintype.card ι : ℝ≥0∞)) (by simpa using hpos.ne')
        (ENNReal.natCast_ne_top _)
      rw [ENNReal.rpow_one, sub_add_cancel] at this
      exact this.symm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hk]; ring

/-- **Poincaré inequality**, vector-valued, `C¹` version. -/
theorem poincare_lipschitzSet_vector {Ω : Set E} {L : ℝ≥0} {R : ℝ}
    (hΩ : IsLipschitzSet L R Ω) (hconn : IsPreconnected Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : E → EuclideanSpace ℝ ι} (hu : ContDiffOn ℝ 1 u Ω) :
    ∃ a : EuclideanSpace ℝ ι, ∫⁻ y in Ω, ‖u y - a‖ₑ ^ p ≤
      (Fintype.card ι : ℝ≥0∞) ^ p * weightedPoincareConst d p (max L 1) R *
        ENNReal.ofReal (diam Ω) ^ p * ∫⁻ y in Ω, ‖fderiv ℝ u y‖ₑ ^ p := by
  obtain ⟨a, ha⟩ := weighted_poincare_vector hΩ hconn hp hu
  refine ⟨a, ha.trans ?_⟩
  rw [mul_assoc _ (ENNReal.ofReal (diam Ω) ^ p), ← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
  refine mul_le_mul' le_rfl (setLIntegral_mono' hΩ.1.measurableSet fun y hy => ?_)
  gcongr
  exact infDist_frontier_le_diam hΩ hy

/-- **Weighted Poincaré inequality**, vector-valued, `W^{1,p}_loc`, `1 ≤ p`: the component `uᵢ`
has weak gradient `G i`. -/
theorem weighted_poincare_sobolev_vector {Ω : Set E} {L : ℝ≥0} {R : ℝ}
    (hΩ : IsLipschitzSet L R Ω) (hconn : IsPreconnected Ω) {p : ℝ} (hp : 1 ≤ p)
    {u : E → EuclideanSpace ℝ ι} {G : ι → E → E}
    (hu : ∀ K, IsCompact K → K ⊆ Ω → ∀ i,
      MemLp (fun x => u x i) (ENNReal.ofReal p) (volume.restrict K))
    (hG : ∀ K, IsCompact K → K ⊆ Ω → ∀ i j,
      MemLp (fun x => G i x j) (ENNReal.ofReal p) (volume.restrict K))
    (hw : ∀ i, HasWeakGrad (G i) (fun x => u x i) Ω) :
    ∃ a : EuclideanSpace ℝ ι, ∫⁻ y in Ω, ‖u y - a‖ₑ ^ p ≤
      (Fintype.card ι : ℝ≥0∞) ^ (p - 1) * weightedPoincareConst d p (max L 1) R *
        ∑ i, ∫⁻ y in Ω, ENNReal.ofReal (infDist y (frontier Ω)) ^ p * ‖G i y‖ₑ ^ p := by
  have hcomp := fun i => weighted_poincare_sobolev hΩ hconn hp (fun K hK hKΩ => hu K hK hKΩ i)
    (fun K hK hKΩ => hG K hK hKΩ i) (hw i)
  choose α hα using hcomp
  refine ⟨WithLp.toLp 2 α, lintegral_vector_le_of_components hp (fun i => ?_) α _ _ hα⟩
  exact (aestronglyMeasurable_restrict_of_isCompact hΩ.1
    fun K hK hKΩ => (hu K hK hKΩ i).aestronglyMeasurable).aemeasurable

/-- **Poincaré inequality**, vector-valued, `W^{1,p}_loc`, `1 ≤ p`. -/
theorem poincare_lipschitzSet_sobolev_vector {Ω : Set E} {L : ℝ≥0} {R : ℝ}
    (hΩ : IsLipschitzSet L R Ω) (hconn : IsPreconnected Ω) {p : ℝ} (hp : 1 ≤ p)
    {u : E → EuclideanSpace ℝ ι} {G : ι → E → E}
    (hu : ∀ K, IsCompact K → K ⊆ Ω → ∀ i,
      MemLp (fun x => u x i) (ENNReal.ofReal p) (volume.restrict K))
    (hG : ∀ K, IsCompact K → K ⊆ Ω → ∀ i j,
      MemLp (fun x => G i x j) (ENNReal.ofReal p) (volume.restrict K))
    (hw : ∀ i, HasWeakGrad (G i) (fun x => u x i) Ω) :
    ∃ a : EuclideanSpace ℝ ι, ∫⁻ y in Ω, ‖u y - a‖ₑ ^ p ≤
      (Fintype.card ι : ℝ≥0∞) ^ (p - 1) * weightedPoincareConst d p (max L 1) R *
        ENNReal.ofReal (diam Ω) ^ p * ∑ i, ∫⁻ y in Ω, ‖G i y‖ₑ ^ p := by
  obtain ⟨a, ha⟩ := weighted_poincare_sobolev_vector hΩ hconn hp hu hG hw
  refine ⟨a, ha.trans ?_⟩
  rw [mul_assoc _ (ENNReal.ofReal (diam Ω) ^ p), Finset.mul_sum (s := Finset.univ)
    (a := ENNReal.ofReal (diam Ω) ^ p)]
  gcongr with i
  rw [← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
  refine setLIntegral_mono' hΩ.1.measurableSet fun y hy => ?_
  gcongr
  exact infDist_frontier_le_diam hΩ hy

end Sobolev
