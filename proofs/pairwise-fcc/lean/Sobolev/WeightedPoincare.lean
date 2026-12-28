/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.WeightedPoincareLocal
import Sobolev.ChainBound

/-!
# Weighted Poincaré inequality (Theorem 5.5 of Conti-Zwicknagl)

For a connected `(L,R)`-Lipschitz set `Ω ⊆ ℝ^d` and `u ∈ C¹(Ω)`, there is `α ∈ ℝ` with
`∫_Ω |u - α|^p ≤ C(d,p,L,R) ∫_Ω dist(·,∂Ω)^p |Du|^p`.

Proof as in the paper: local estimates at scale `ρ ≍ ε / (d² L)` at all points of `closure Ω`
(`weighted_poincare_local`), a finite cover of `closure Ω` by `≤ K(d,L,R)` balls of radius `ρ/2`
(`exists_finset_cover_closure`), comparison of the constants on overlapping balls via the lower
volume bound `volume_inter_ball_ge`, and a chain argument using connectedness (`chain_bound`).
Only `C¹` functions are treated; the extension to `W^{1,p}_loc` is by density.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open MeasureTheory Metric Set Function
open scoped ENNReal NNReal

namespace Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `∫_⋃ f ≤ ∑ ∫ f` for finite unions. -/
lemma lintegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (t : Finset ι) (S : ι → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ y in ⋃ i ∈ t, S i, f y ∂μ ≤ ∑ i ∈ t, ∫⁻ y in S i, f y ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- Change of the constant: `∫_S |u - a|^p ≤ 2^(p-1) (∫_S |u - b|^p + |b - a|^p |S|)`. -/
lemma lintegral_sub_const_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (S : Set α)
    (u : α → ℝ) (a b : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ y in S, ‖u y - a‖ₑ ^ p ∂μ ≤
      2 ^ (p - 1) * (∫⁻ y in S, ‖u y - b‖ₑ ^ p ∂μ + ‖b - a‖ₑ ^ p * μ S) := by
  calc ∫⁻ y in S, ‖u y - a‖ₑ ^ p ∂μ
      ≤ ∫⁻ y in S, 2 ^ (p - 1) * (‖u y - b‖ₑ ^ p + ‖b - a‖ₑ ^ p) ∂μ := by
        refine lintegral_mono fun y => ?_
        calc ‖u y - a‖ₑ ^ p ≤ (‖u y - b‖ₑ + ‖b - a‖ₑ) ^ p := by
              gcongr
              calc ‖u y - a‖ₑ = ‖(u y - b) + (b - a)‖ₑ := by ring_nf
                _ ≤ _ := eNorm_add_le _ _
          _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ measurable_const,
          setLIntegral_const]

/-- Difference of two constants: `|S| |a - b|^p ≤ 2^(p-1) (∫_S |u - a|^p + ∫_S |u - b|^p)`. -/
lemma measure_mul_enorm_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (S : Set α)
    {u : α → ℝ} (hu : AEMeasurable u (μ.restrict S)) (a b : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    μ S * ‖a - b‖ₑ ^ p ≤
      2 ^ (p - 1) * (∫⁻ y in S, ‖u y - a‖ₑ ^ p ∂μ + ∫⁻ y in S, ‖u y - b‖ₑ ^ p ∂μ) := by
  calc μ S * ‖a - b‖ₑ ^ p = ∫⁻ _ in S, ‖a - b‖ₑ ^ p ∂μ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in S, 2 ^ (p - 1) * (‖u y - a‖ₑ ^ p + ‖u y - b‖ₑ ^ p) ∂μ := by
        refine lintegral_mono fun y => ?_
        calc ‖a - b‖ₑ ^ p ≤ (‖u y - a‖ₑ + ‖u y - b‖ₑ) ^ p := by
              gcongr
              calc ‖a - b‖ₑ = ‖(u y - b) - (u y - a)‖ₑ := by ring_nf
                _ ≤ ‖u y - b‖ₑ + ‖u y - a‖ₑ := eNorm_sub_le
                _ = _ := add_comm _ _
          _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by simp)]
        rw [lintegral_add_left' ((hu.sub_const a).eNorm.pow_const p)]

/-- Number of balls in the cover (packing bound), for `L ≥ 1`. -/
def coverCount (d : ℕ) (L R : ℝ) : ℝ := (1 + 64 * d * L * (d + 2) * R) ^ d

/-- The constant of the weighted Poincaré inequality, for `L ≥ 1`. -/
def weightedPoincareConst (d : ℕ) (p L R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (coverCount d L R) * 2 ^ (p - 1) * localConst d p L *
    (1 + 2 ^ p * ENNReal.ofReal ((2 * (2 + L)) ^ d) * ENNReal.ofReal (coverCount d L R) ^ p)

/-- **Weighted Poincaré inequality** (Theorem 5.5 of Conti-Zwicknagl), `C¹` version, `L ≥ 1`. -/
theorem weighted_poincare_of_one_le [NeZero d] {Ω : Set E} {L : ℝ≥0} (hL : 1 ≤ L) {R : ℝ}
    (hΩ : IsLipschitzSet L R Ω) (hconn : IsPreconnected Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    ∃ α : ℝ, ∫⁻ y in Ω, ‖u y - α‖ₑ ^ p ≤ weightedPoincareConst d p L R *
      ∫⁻ y in Ω, ENNReal.ofReal (infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p := by
  classical
  set W := ∫⁻ y in Ω, ENNReal.ofReal (infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p with hW
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  have hbdd := hΩ.isBounded
  obtain ⟨hΩo, ε, hε, hdiam, hc⟩ := hΩ
  have hp0 : 0 < p := by linarith
  have hLr : (1 : ℝ) ≤ L := hL
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hRε : 0 < R * ε := by obtain ⟨x, hx⟩ := hne; simpa using hdiam x hx x hx
  have hfr : (frontier Ω).Nonempty := by
    rw [nonempty_frontier_iff]
    exact ⟨hne, fun h => NormedSpace.unbounded_univ ℝ E (h ▸ hbdd)⟩
  set ρ : ℝ := ε / (16 * d * L * (d + 2)) with hρdef
  have hρ : 0 < ρ := by positivity
  set s : ℝ := ρ / 2 with hsdef
  have hs : 0 < s := by positivity
  have hρε : 16 * (d : ℝ) * L * ((d + 2) * ρ) = ε := by rw [hρdef]; field_simp
  have hsε : s ≤ ε := by
    have h1 : 1 ≤ (d : ℝ) * L := one_le_mul_of_one_le_of_one_le hd hLr
    have : 1 ≤ 16 * (d : ℝ) * L * (d + 2) := by nlinarith
    have : ρ ≤ ε := by rw [hρdef]; exact div_le_self hε.le this
    linarith
  obtain ⟨t, htΩ, htcov, htcard⟩ := exists_finset_cover_closure hs hRε.le hdiam
  have hcount : (t.card : ℝ) ≤ coverCount d L R := by
    refine htcard.trans_eq ?_
    rw [coverCount, hsdef, hρdef]
    field_simp
    ring
  have hloc : ∀ x ∈ closure Ω, ∃ α : ℝ,
      ∫⁻ y in Ω ∩ ball x ρ, ‖u y - α‖ₑ ^ p ≤ localConst d p L * W :=
    fun x hx => weighted_poincare_local hΩo hL hc hfr hx hρ hρε.le hp hu
  choose! α hα using hloc
  set C1 := localConst d p L
  set v0 : ℝ≥0∞ := ENNReal.ofReal ((s / (2 * (2 + L))) ^ d) * volume (ball (0 : E) 1) with hv0def
  have hv0 : v0 ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (measure_ball_pos _ _ one_pos).ne'
  have hv0top : v0 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hmeas : AEMeasurable u (volume.restrict Ω) :=
    hu.continuousOn.aemeasurable hΩo.measurableSet
  set A : ℝ≥0∞ := 2 ^ p * C1 * W with hA
  have h2p : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by ring, ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
      ENNReal.rpow_one]
  have hsub : ∀ x z, z ∈ ball x s → Ω ∩ ball z s ⊆ Ω ∩ ball x ρ := by
    intro x z hx y ⟨hyΩ, hy⟩
    refine ⟨hyΩ, ?_⟩
    rw [mem_ball] at *
    calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
      _ < s + s := add_lt_add hy hx
      _ = ρ := by rw [hsdef]; ring
  have hedge : ∀ k ∈ t, ∀ j ∈ t, (ball k s ∩ ball j s ∩ Ω).Nonempty →
      edist (α k) (α j) ≤ (A / v0) ^ p⁻¹ := by
    rintro k hk j hj ⟨z, ⟨hzk, hzj⟩, hzΩ⟩
    have hvol := volume_inter_ball_ge hΩo hε hc (subset_closure hzΩ) hs hsε
    have h1 := measure_mul_enorm_sub_le (μ := volume) (Ω ∩ ball z s)
      (hmeas.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) (α k) (α j) hp
    have h2 : v0 * ‖α k - α j‖ₑ ^ p ≤ A := by
      calc v0 * ‖α k - α j‖ₑ ^ p ≤ volume (Ω ∩ ball z s) * ‖α k - α j‖ₑ ^ p := by gcongr
        _ ≤ _ := h1
        _ ≤ 2 ^ (p - 1) * (C1 * W + C1 * W) := by
            gcongr
            · exact (lintegral_mono_set (hsub k z hzk)).trans (hα k (htΩ hk))
            · exact (lintegral_mono_set (hsub j z hzj)).trans (hα j (htΩ hj))
        _ = A := by rw [← two_mul, hA, ← h2p]; ring
    rw [eDist_eq_eNorm_sub]
    calc ‖α k - α j‖ₑ = (‖α k - α j‖ₑ ^ p) ^ p⁻¹ := (ENNReal.rpow_rpow_inv hp0.ne' _).symm
      _ ≤ (A / v0) ^ p⁻¹ := by
        gcongr
        rw [ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hv0top), mul_comm]
        exact h2
  have hmeet : ∀ k ∈ t, (ball k s ∩ Ω).Nonempty := by
    intro k hk
    obtain ⟨b, hb, hkb⟩ := Metric.mem_closure_iff.1 (htΩ hk) s hs
    exact ⟨b, by rwa [mem_ball, dist_comm], hb⟩
  have hchain := chain_bound hconn t (fun k => ball k s) (fun _ _ => isOpen_ball)
    (subset_closure.trans htcov) hmeet α hedge
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨k0, hk0, -⟩ := mem_iUnion₂.1 (htcov (subset_closure hx0))
  refine ⟨α k0, ?_⟩
  set N : ℝ≥0∞ := (t.card : ℝ≥0∞) with hNdef
  set K : ℝ≥0∞ := ENNReal.ofReal ((2 * (2 + L)) ^ d) with hK
  have hball : ∀ k : E, volume (ball k s) = K * v0 := by
    intro k
    rw [Measure.addHaar_ball volume k hs.le, finrank_euclideanSpace_fin, hK, hv0def, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_div_cancel₀ _ (by positivity)]
  have hterm : ∀ k ∈ t, ∫⁻ y in Ω ∩ ball k s, ‖u y - α k0‖ₑ ^ p ≤
      2 ^ (p - 1) * (C1 * W + K * N ^ p * A) := by
    intro k hk
    refine (lintegral_sub_const_le _ u (α k0) (α k) hp).trans ?_
    refine mul_le_mul_right (add_le_add ?_ ?_) _
    · refine (lintegral_mono_set ?_).trans (hα k (htΩ hk))
      exact inter_subset_inter_right _ (ball_subset_ball (by linarith))
    · have hk' := hchain k hk k0 hk0
      rw [eDist_eq_eNorm_sub] at hk'
      calc ‖α k - α k0‖ₑ ^ p * volume (Ω ∩ ball k s)
          ≤ (N * (A / v0) ^ p⁻¹) ^ p * (K * v0) := by
            gcongr
            rw [← hball]; exact measure_mono inter_subset_right
        _ = K * N ^ p * (v0 * (A / v0)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.rpow_inv_rpow hp0.ne']; ring
        _ = K * N ^ p * A := by rw [ENNReal.mul_div_cancel hv0 hv0top]
  have hN : N ≤ ENNReal.ofReal (coverCount d L R) := by
    rw [hNdef, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcount
  calc ∫⁻ y in Ω, ‖u y - α k0‖ₑ ^ p
      ≤ ∫⁻ y in ⋃ k ∈ t, Ω ∩ ball k s, ‖u y - α k0‖ₑ ^ p := by
        refine lintegral_mono_set fun y hy => ?_
        obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (htcov (subset_closure hy))
        exact mem_iUnion₂.2 ⟨k, hk, hy, hyk⟩
    _ ≤ ∑ k ∈ t, ∫⁻ y in Ω ∩ ball k s, ‖u y - α k0‖ₑ ^ p := lintegral_biUnion_finset_le _ _ _
    _ ≤ ∑ k ∈ t, 2 ^ (p - 1) * (C1 * W + K * N ^ p * A) := Finset.sum_le_sum hterm
    _ = N * 2 ^ (p - 1) * C1 * (1 + 2 ^ p * K * N ^ p) * W := by
        rw [Finset.sum_const, nsmul_eq_mul, hA]; ring
    _ ≤ weightedPoincareConst d p L R * W := by
        rw [weightedPoincareConst]
        gcongr

/-- **Weighted Poincaré inequality** (Theorem 5.5 of Conti-Zwicknagl), `C¹` version: the constant
depends only on `d`, `p`, `L`, `R`. -/
theorem weighted_poincare [NeZero d] {Ω : Set E} {L : ℝ≥0} {R : ℝ}
    (hΩ : IsLipschitzSet L R Ω) (hconn : IsPreconnected Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    ∃ α : ℝ, ∫⁻ y in Ω, ‖u y - α‖ₑ ^ p ≤ weightedPoincareConst d p (max L 1) R *
      ∫⁻ y in Ω, ENNReal.ofReal (infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p := by
  have h := weighted_poincare_of_one_le (le_max_right L 1) (hΩ.mono (le_max_left L 1) le_rfl)
    hconn hp hu
  simpa using h

/-- **Poincaré inequality** (Theorem 5.8 of Conti-Zwicknagl), `C¹` version. -/
theorem poincare_lipschitzSet [NeZero d] {Ω : Set E} {L : ℝ≥0} {R : ℝ}
    (hΩ : IsLipschitzSet L R Ω) (hconn : IsPreconnected Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    ∃ α : ℝ, ∫⁻ y in Ω, ‖u y - α‖ₑ ^ p ≤ weightedPoincareConst d p (max L 1) R *
      ENNReal.ofReal (diam Ω) ^ p * ∫⁻ y in Ω, ‖fderiv ℝ u y‖ₑ ^ p := by
  obtain ⟨α, hα⟩ := weighted_poincare hΩ hconn hp hu
  refine ⟨α, hα.trans ?_⟩
  rw [mul_assoc, ← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
  gcongr _ * ?_
  refine setLIntegral_mono' hΩ.isOpen.measurableSet fun y hy => ?_
  gcongr
  rcases (frontier Ω).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h, infDist_empty]; exact diam_nonneg
  · rw [← diam_closure]
    exact (infDist_le_dist_of_mem hz).trans (dist_le_diam_of_mem hΩ.isBounded.closure
      (subset_closure hy) (frontier_subset_closure hz))

end Sobolev
