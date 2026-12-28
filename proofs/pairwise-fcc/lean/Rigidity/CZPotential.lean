-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZExtension
import Sobolev.PoincareBox

/-!
# Calderón–Zygmund, step 7b (part 1): curl-free limits of gradients are gradients

On a box `B = Box a b`, a field `G ∈ L^r(B)` (`r ≥ 1`) that is an `L^r(B)`-limit of gradients of
smooth functions is a weak gradient: `G = Dz` with `z ∈ L^r(B)` (`exists_potential_box`).
Proof: the normalized primitives `φ_k − ⨍_B φ_k` are Cauchy in `L^r(B)` by the Poincaré
inequality on boxes (`Sobolev.poincare_box_mean`), and weak derivatives are closed under `L^r`
convergence (`HasWeakPartialDeriv.of_eLpNormApprox_p`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Rigidity
namespace CZ

open DeGiorgi Sobolev

variable {n : ℕ} [NeZero n]

/-- **Poincaré on a box, `eLpNorm` form**:
`‖u − ⨍_B u‖_{L^r(B)} ≤ 2 n² L ∑ₖ ‖∂ₖu‖_{L^r(B)}` for `u ∈ C¹`, `L ≥` all side lengths. -/
lemma poincare_box_eLpNorm {a b : E n} (hab : ∀ i, a i < b i) {r : ℝ} (hr : 1 ≤ r) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ i, b i - a i ≤ L) {u : E n → ℝ} (hu : ContDiff ℝ 1 u) :
    eLpNorm (fun x => u x - ⨍ y in Box a b, u y) (ENNReal.ofReal r) (volume.restrict (Box a b)) ≤
      ENNReal.ofReal (2 * n ^ 2 * L) *
        ∑ k, eLpNorm (HarmonicSplit.pdf u k) (ENNReal.ofReal r) (volume.restrict (Box a b)) := by
  have hr0 : 0 < r := by linarith
  set μ := volume.restrict (Box a b)
  have hcont : Continuous fun x => fderiv ℝ u x := hu.continuous_fderiv one_ne_zero
  have hpdm : ∀ k, AEStronglyMeasurable (HarmonicSplit.pdf u k) μ := fun k =>
    (hcont.clm_apply continuous_const).aestronglyMeasurable
  set S := ∑ k, eLpNorm (HarmonicSplit.pdf u k) (ENNReal.ofReal r) μ with hS
  have h1 := poincare_box_mean hab hu.contDiffOn hr hL
  -- `∫ ‖Du‖^r ≤ n^{r-1} ∑ₖ ∫ ‖∂ₖ u‖^r ≤ n^{r-1} · n · S^r`
  have hk : ∀ k, ∫⁻ x in Box a b, ‖HarmonicSplit.pdf u k x‖ₑ ^ r = eLpNorm (HarmonicSplit.pdf u k)
      (ENNReal.ofReal r) μ ^ r := by
    intro k
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hr0]) ENNReal.ofReal_ne_top (hpdm k),
      ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
      ENNReal.rpow_one]
  have h2 : ∫⁻ x in Box a b, ‖fderiv ℝ u x‖ₑ ^ r ≤ (n : ℝ≥0∞) ^ (r - 1) * ((n : ℝ≥0∞) * S ^ r) := by
    calc ∫⁻ x in Box a b, ‖fderiv ℝ u x‖ₑ ^ r
        ≤ ∫⁻ x in Box a b, (n : ℝ≥0∞) ^ (r - 1) *
            ∑ k : Fin n, ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ₑ ^ r :=
          lintegral_mono fun x => enorm_rpow_le_sum_single hr _
      _ = (n : ℝ≥0∞) ^ (r - 1) * ∑ k : Fin n, ∫⁻ x in Box a b,
            ‖HarmonicSplit.pdf u k x‖ₑ ^ r := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            (ENNReal.natCast_ne_top n))]
          congr 1
          exact lintegral_finsetSum' _ fun k _ => ((hpdm k).eNorm.pow_const r)
      _ ≤ (n : ℝ≥0∞) ^ (r - 1) * ((n : ℝ≥0∞) * S ^ r) := by
          refine mul_le_mul' le_rfl ?_
          calc ∑ k : Fin n, ∫⁻ x in Box a b, ‖HarmonicSplit.pdf u k x‖ₑ ^ r
              ≤ ∑ _k : Fin n, S ^ r := Finset.sum_le_sum fun k _ => by
                rw [hk]
                exact ENNReal.rpow_le_rpow (Finset.single_le_sum
                  (f := fun k => eLpNorm (HarmonicSplit.pdf u k) (ENNReal.ofReal r) μ)
                  (fun _ _ => zero_le) (Finset.mem_univ k)) hr0.le
            _ = (n : ℝ≥0∞) * S ^ r := by simp
  -- combine
  have hm : AEStronglyMeasurable (fun x => u x - ⨍ y in Box a b, u y) μ :=
    (hu.continuous.sub continuous_const).aestronglyMeasurable
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have h3 : eLpNorm (fun x => u x - ⨍ y in Box a b, u y) (ENNReal.ofReal r) μ ^ r ≤
      (ENNReal.ofReal (2 * n ^ 2 * L) * S) ^ r := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hr0]) ENNReal.ofReal_ne_top hm,
      ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
      ENNReal.rpow_one]
    refine h1.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)).trans (le_of_eq ?_))
    have e1 : (n : ℝ≥0∞) ^ (r - 1) * ((n : ℝ≥0∞) * S ^ r) = (n : ℝ≥0∞) ^ r * S ^ r := by
      have : (n : ℝ≥0∞) ^ (r - 1) * (n : ℝ≥0∞) = (n : ℝ≥0∞) ^ r := by
        conv_lhs => rhs; rw [← ENNReal.rpow_one (n : ℝ≥0∞)]
        rw [← ENNReal.rpow_add _ _ hn0 (ENNReal.natCast_ne_top n), sub_add_cancel]
      rw [← mul_assoc, this]
    rw [e1, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    have e2 : ENNReal.ofReal (2 * n ^ 2 * L) = 2 * (ENNReal.ofReal (n * L) * (n : ℝ≥0∞)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    rw [e2, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    ring
  exact (ENNReal.rpow_le_rpow_iff hr0).1 h3

/-- **A limit of gradients on a box is a weak gradient.** -/
theorem exists_potential_box {a b : E n} (hab : ∀ i, a i < b i) {r : ℝ} (hr : 1 ≤ r)
    {G : Fin n → E n → ℝ} (hG : ∀ i, MemLp (G i) (ENNReal.ofReal r) (volume.restrict (Box a b)))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ φ : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∀ i, eLpNorm (fun x => HarmonicSplit.pdf φ i x - G i x) (ENNReal.ofReal r)
        (volume.restrict (Box a b)) ≤ ENNReal.ofReal ε) :
    ∃ z : E n → ℝ, MemLp z (ENNReal.ofReal r) (volume.restrict (Box a b)) ∧
      ∀ i, HasWeakPartialDeriv i (G i) z (Box a b) := by
  set μ := volume.restrict (Box a b) with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_Box a b
  set R := ENNReal.ofReal r with hR
  have hR1 : (1 : ℝ≥0∞) ≤ R := by rw [hR, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  set L : ℝ := ∑ i, (b i - a i) with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => (sub_pos.2 (hab i)).le
  have hLi : ∀ i, b i - a i ≤ L := fun i =>
    Finset.single_le_sum (f := fun i => b i - a i) (fun j _ => (sub_pos.2 (hab j)).le)
      (Finset.mem_univ i)
  set K : ℝ := 2 * n ^ 2 * L with hK
  have hK0 : 0 ≤ K := by positivity
  set ε : ℕ → ℝ := fun k => (1 / 2) ^ k / (4 * (n * K + 1)) with hε
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  choose φ hφ hφc hφa using fun k => happrox (ε k) (hε0 k)
  set z : ℕ → E n → ℝ := fun k x => φ k x - ⨍ y in Box a b, φ k y with hz
  have hzc : ∀ k, Continuous (z k) := fun k => (hφ k).continuous.sub continuous_const
  have hzR : ∀ k, MemLp (z k) R μ := fun k =>
    ((hφ k).continuous.memLp_of_hasCompactSupport (hφc k)).restrict _ |>.sub (memLp_const _)
  have hpdc : ∀ k i, Continuous (HarmonicSplit.pdf (φ k) i) := fun k i =>
    ((hφ k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : ∀ k, Integrable (φ k) μ := fun k =>
    ((hφ k).continuous.integrable_of_hasCompactSupport (hφc k)).restrict
  -- Cauchy estimate
  have hcau : ∀ N j m : ℕ, N ≤ j → N ≤ m →
      eLpNorm (z j - z m) R μ < ENNReal.ofReal ((1 / 2) ^ N) := by
    intro N j m hj hm
    set u : E n → ℝ := fun x => φ j x - φ m x with hu
    have huc : ContDiff ℝ 1 u := ((hφ j).sub (hφ m)).of_le (by simp)
    have hzu : z j - z m = fun x => u x - ⨍ y in Box a b, u y := by
      have hI : ∫ y in Box a b, (φ j y - φ m y) =
          (∫ y in Box a b, φ j y) - ∫ y in Box a b, φ m y := integral_sub (hint j) (hint m)
      funext x
      simp only [hz, hu, Pi.sub_apply, setAverage_eq, hI, smul_eq_mul]
      ring
    have hpdu : ∀ i, HarmonicSplit.pdf u i = fun x =>
        HarmonicSplit.pdf (φ j) i x - HarmonicSplit.pdf (φ m) i x := fun i => by
      funext x
      simp only [HarmonicSplit.pdf, hu]
      rw [fderiv_fun_sub ((hφ j).differentiable (by simp) x) ((hφ m).differentiable (by simp) x)]
      rfl
    have hP := poincare_box_eLpNorm hab hr hL0 hLi huc
    rw [← hzu] at hP
    have hsum : ∑ i, eLpNorm (HarmonicSplit.pdf u i) R μ ≤
        n * (ENNReal.ofReal (ε j) + ENNReal.ofReal (ε m)) := by
      calc ∑ i, eLpNorm (HarmonicSplit.pdf u i) R μ
          ≤ ∑ _i : Fin n, (ENNReal.ofReal (ε j) + ENNReal.ofReal (ε m)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hpdu i]
            refine le_trans (le_of_eq ?_) ((eLpNorm_sub_le
              (f := fun x => HarmonicSplit.pdf (φ j) i x - G i x)
              (g := fun x => HarmonicSplit.pdf (φ m) i x - G i x) hR1).trans
              (add_le_add (hφa j i) (hφa m i)))
            congr 1; ext x; simp
        _ = n * (ENNReal.ofReal (ε j) + ENNReal.ofReal (ε m)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine lt_of_le_of_lt (hP.trans (mul_le_mul' le_rfl hsum)) ?_
    rw [← ENNReal.ofReal_add (hε0 j).le (hε0 m).le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_mul hK0]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hjN : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have hmN : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hpos : (0 : ℝ) < (1 / 2) ^ N := by positivity
    have hnK : 0 ≤ (n : ℝ) * K := by positivity
    simp only [hε]
    rw [← add_div, mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hB : ∑' N : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ N) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  obtain ⟨zl, hzl, hlim⟩ := Lp.cauchy_complete_eLpNorm hR1 hzR hB hcau
  refine ⟨zl, hzl, fun i => ?_⟩
  -- closure of weak derivatives
  have hwd : ∀ k, HasWeakPartialDeriv i (HarmonicSplit.pdf (φ k) i) (z k) (Box a b) := by
    intro k
    have h := HasWeakPartialDeriv.of_contDiff (isOpen_Box a b) (i := i)
      (((hφ k).sub contDiff_const).of_le (by simp) : ContDiff ℝ 1 (z k))
    have e : (fun x => fderiv ℝ (z k) x (EuclideanSpace.single i 1)) =
        HarmonicSplit.pdf (φ k) i := by
      funext x
      simp only [hz, HarmonicSplit.pdf]
      rw [fderiv_sub_const]
    rwa [e] at h
  have hεt : Tendsto (fun k => ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).div_const (4 * (n * K + 1))
    simpa [hε] using this
  refine HasWeakPartialDeriv.of_eLpNormApprox_p (isOpen_Box a b) hr hzl (hG i) hwd
    (fun k => (hzR k).sub hzl) hlim
    (fun k => (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hR1).ne').mpr
      (lt_of_le_of_lt (hφa k i) ENNReal.ofReal_lt_top))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεt (fun k => bot_le)
      fun k => hφa k i)

end CZ
end Rigidity
