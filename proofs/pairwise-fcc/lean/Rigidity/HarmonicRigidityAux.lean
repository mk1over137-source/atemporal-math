/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicMatrix

/-!
# Harmonic rigidity: auxiliary estimates

First half of the proof of Lemma 3.6 (`propFJMinteriorharm`).  Throughout `w : ℝⁿ → ℝⁿ` has harmonic
components in `Q = (-2,2)ⁿ` and `fnorm (Dw)` is integrable on `Q`; we write
`δ(w) = ∫_Q dist(Dw, SO(n))` (`Harmonic.delta`).

* `fnorm_fderiv_le_of_mem`: sup bound `fnorm (Dw) ≤ C ∫_Q fnorm Dw` on `(-15/8,15/8)ⁿ`;
* `integral_Hsq_le`: `∫_{(-3/2,3/2)ⁿ} |D²w|² ≤ C δ(1+δ)`-type bound;
* `Hsq_le_of_mem`: sup bound for `|D²w|²` on `(-5/4,5/4)ⁿ`;
* `fnorm_fderiv_sub_le`: oscillation of `Dw` on convex sets from a Hessian bound.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Rigidity
namespace Harmonic

open Rigidity.Mollifier Rigidity.BabyKorn

variable {n : ℕ}

section Basic

variable {w : E n → E n}

lemma contDiffAt_of_comp {U : Set (E n)} (hU : IsOpen U)
    (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U) {x : E n} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ w x :=
  contDiffAt_euclidean.2 fun i =>
    (contDiffOn_of_harmonic hU (hw i) x hx).contDiffAt (hU.mem_nhds hx)

lemma continuousOn_fderiv {U : Set (E n)} (hU : IsOpen U)
    (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U) :
    ContinuousOn (fun x => fderiv ℝ w x) U := fun x hx =>
  ((contDiffAt_of_comp hU hw hx).fderiv_right (m := 1) (by simp)).continuousAt.continuousWithinAt

lemma continuousOn_fnorm_fderiv {U : Set (E n)} (hU : IsOpen U)
    (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U) :
    ContinuousOn (fun x => fnorm (fderiv ℝ w x)) U :=
  continuous_fnorm.comp_continuousOn (continuousOn_fderiv hU hw)

lemma continuousOn_distSO_fderiv {U : Set (E n)} (hU : IsOpen U)
    (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U) :
    ContinuousOn (fun x => distSO (fderiv ℝ w x)) U :=
  continuous_distSO.comp_continuousOn (continuousOn_fderiv hU hw)

/-- `δ(w) = ∫_Q dist(Dw, SO(n))`, the `L¹` norm of the distance to `SO(n)`. -/
def delta (w : E n → E n) : ℝ := ∫ x in cube (0 : E n) 2, distSO (fderiv ℝ w x)

lemma cube_subset_cube_of_mem {x₀ y : E n} {a r b : ℝ} (hy : y ∈ cube x₀ a) (h : a + r ≤ b) :
    cube y r ⊆ cube x₀ b := by
  intro z hz i
  have h1 := hy i
  have h2 := hz i
  calc |z i - x₀ i| = |(z i - y i) + (y i - x₀ i)| := by ring_nf
    _ ≤ |z i - y i| + |y i - x₀ i| := abs_add_le _ _
    _ < b := by linarith

/-- sup bound constant -/
def supConst (n : ℕ) (r : ℝ) : ℝ := n ^ 2 * (fbSup / ((r / 4) ^ n * bumpMass n))

lemma supConst_nonneg [NeZero n] (r : ℝ) (hr : 0 < r) : 0 ≤ supConst n r := by
  have := bumpMass_pos (n := n); have := fbSup_nonneg
  unfold supConst; positivity

/-- Operator norm of the derivative of a scalar function in terms of its partial derivatives. -/
lemma norm_fderiv_le_pd {g : E n → ℝ} {z : E n} :
    ‖fderiv ℝ g z‖ ≤ Real.sqrt (∑ k, (pd k g z) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  set a : E n := WithLp.toLp 2 (fun k => pd k g z) with ha
  have hv : v = ∑ k, v k • e k := by
    ext m
    simp [Finset.sum_apply, e, Pi.single_apply]
  have h1 : fderiv ℝ g z v = inner ℝ a v := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ha, pd, e]
  have h2 : ‖a‖ = Real.sqrt (∑ k, (pd k g z) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [ha]
  rw [h1, ← h2, mul_comm]
  exact (norm_inner_le_norm a v).trans (le_of_eq (mul_comm _ _))

/-- `h(y)² ≤ C ∫_{cube} h²` for harmonic `h` (`p = 2` case of `abs_rpow_le_of_harmonic`). -/
lemma sq_le_integral_sq [NeZero n] {h : E n → ℝ} {y : E n} {r : ℝ} (hr : 0 < r)
    (hh : InnerProductSpace.HarmonicOnNhd h (cube y r))
    (hint : IntegrableOn (fun x => h x ^ 2) (cube y r)) :
    h y ^ 2 ≤ (fbSup / ((r / 4) ^ n * bumpMass n)) ^ (2 : ℝ) * (2 * r) ^ ((n : ℝ) * (2 - 1)) *
      ∫ x in cube y r, h x ^ 2 := by
  have hy : y ∈ cube y (r / 2) := fun i => by
    simp only [sub_self, abs_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]; positivity
  have h1 := abs_rpow_le_of_harmonic hr hh (p := 2) (by norm_num)
    (by simpa [Real.rpow_two, sq_abs] using hint) hy
  simpa [Real.rpow_two, sq_abs, mul_comm, mul_assoc, mul_left_comm] using h1

/-- the constant in the pointwise bound for the Hessian -/
def hessSupConst (n : ℕ) : ℝ :=
  (fbSup / (((1 / 4 : ℝ) / 4) ^ n * bumpMass n)) ^ (2 : ℝ) * (2 * (1 / 4 : ℝ)) ^ ((n : ℝ) * (2 - 1))

lemma hessSupConst_nonneg [NeZero n] : 0 ≤ hessSupConst n := by
  have := bumpMass_pos (n := n); have := fbSup_nonneg
  unfold hessSupConst; positivity

variable (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) (cube (0 : E n) 2))
  (hF : IntegrableOn (fun x => fnorm (fderiv ℝ w x)) (cube (0 : E n) 2))

include hw hF

lemma integrableOn_distSO_fderiv :
    IntegrableOn (fun x => distSO (fderiv ℝ w x)) (cube (0 : E n) 2) := by
  have hU := isOpen_cube (0 : E n) 2
  have hc : IntegrableOn (fun _ : E n => Real.sqrt n) (cube (0 : E n) 2) :=
    integrableOn_const (by rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  refine Integrable.mono' (hF.add hc)
    ((continuousOn_distSO_fderiv hU hw).aestronglyMeasurable hU.measurableSet)
    (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (distSO_nonneg _)]
  have := distSO_le_fnorm_sub_one (fderiv ℝ w x)
  have h2 := fnorm_sub_le (fderiv ℝ w x) 1
  rw [fnorm_one] at h2
  linarith

omit hw hF in
lemma delta_nonneg : 0 ≤ delta w :=
  setIntegral_nonneg (isOpen_cube _ _).measurableSet fun _ _ => distSO_nonneg _

/-- `L¹` bound: `∫_Q fnorm Dw ≤ δ + √n · 4ⁿ`. -/
lemma integral_fnorm_le :
    ∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x) ≤ delta w + Real.sqrt n * 4 ^ n := by
  have hd := integrableOn_distSO_fderiv hw hF
  have hc : IntegrableOn (fun _ : E n => Real.sqrt n) (cube (0 : E n) 2) :=
    integrableOn_const (by rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  calc ∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x)
      ≤ ∫ x in cube (0 : E n) 2, (distSO (fderiv ℝ w x) + Real.sqrt n) :=
        setIntegral_mono_on hF (hd.add hc) (isOpen_cube _ _).measurableSet fun x _ =>
          fnorm_le_distSO_add _
    _ = delta w + Real.sqrt n * 4 ^ n := by
        rw [integral_add hd hc, setIntegral_const, delta]
        congr 1
        rw [Measure.real, volume_cube_toReal _ (by norm_num), smul_eq_mul, mul_comm]
        norm_num

/-- **Sup bound for `Dw`**: `fnorm (Dw(y)) ≤ C ∫_Q fnorm Dw` on `(-15/8, 15/8)ⁿ`. -/
lemma fnorm_fderiv_le [NeZero n] {y : E n} (hy : y ∈ cube (0 : E n) (15 / 8)) :
    fnorm (fderiv ℝ w y) ≤ supConst n (1 / 8) * ∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x) := by
  have hU := isOpen_cube (0 : E n) 2
  have hsub : cube y (1 / 8) ⊆ cube (0 : E n) 2 := cube_subset_cube_of_mem hy (by norm_num)
  have h1 := fnorm_le_integral (Φ := fderiv ℝ w) (y := y) (r := 1 / 8) (by norm_num)
    (fun i j => (harmMat_fderiv hU hw i j).mono hsub) (hF.mono_set hsub)
  refine h1.trans ?_
  unfold supConst
  have h0 : 0 ≤ (n : ℝ) ^ 2 * (fbSup / (((1 / 8 : ℝ) / 4) ^ n * bumpMass n)) :=
    supConst_nonneg (n := n) (1 / 8) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ h0
  exact setIntegral_mono_set hF (Eventually.of_forall fun x => fnorm_nonneg _)
    (Eventually.of_forall hsub)

omit hF in
lemma Ssq_eq_of_mem {x : E n} (hx : x ∈ cube (0 : E n) 2) :
    Ssq w x = fnorm (fderiv ℝ w x) ^ 2 :=
  Ssq_eq_fnorm_sq (differentiableAt_of_comp (isOpen_cube _ _) hw hx)

/-- **`L²` bound for the Hessian in terms of `δ`.** -/
lemma integral_Hsq_le [NeZero n] :
    ∫ x in cube (0 : E n) (3 / 2), Hsq w x ≤
      lapBound n / 2 * ((supConst n (1 / 8) * (∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x))
        + Real.sqrt n) * delta w) := by
  have hU := isOpen_cube (0 : E n) 2
  have h1 := hessian_L2_bound hw
  have hd := integrableOn_distSO_fderiv hw hF
  set M : ℝ := supConst n (1 / 8) * ∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x) with hM
  have hsub : cube (0 : E n) (15 / 8) ⊆ cube (0 : E n) 2 := cube_mono _ (by norm_num)
  have hcsub : ccube (0 : E n) (15 / 8) ⊆ cube (0 : E n) 2 := fun x hx i => by
    have := hx i
    simp only [PiLp.zero_apply, sub_zero] at this ⊢
    linarith
  have hcont : ContinuousOn (fun x => |Ssq w x - n|) (ccube (0 : E n) (15 / 8)) := by
    intro x hx
    exact ((contDiffAt_Ssq hU hw (hcsub hx)).continuousAt.sub
      continuousAt_const).abs.continuousWithinAt
  have hI : IntegrableOn (fun x => |Ssq w x - n|) (cube (0 : E n) (15 / 8)) :=
    (hcont.integrableOn_compact (isCompact_ccube _ _)).mono_set (cube_subset_ccube _ _)
  have hpt : ∀ x ∈ cube (0 : E n) (15 / 8), |Ssq w x - n| ≤ (M + Real.sqrt n) *
      distSO (fderiv ℝ w x) := by
    intro x hx
    rw [Ssq_eq_of_mem hw (hsub hx)]
    refine (abs_fnorm_sq_sub_le _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (distSO_nonneg _)
    have := fnorm_fderiv_le hw hF hx
    linarith
  have h2 : ∫ x in cube (0 : E n) (15 / 8), |Ssq w x - n| ≤
      (M + Real.sqrt n) * delta w := by
    calc _ ≤ ∫ x in cube (0 : E n) (15 / 8), (M + Real.sqrt n) * distSO (fderiv ℝ w x) :=
          setIntegral_mono_on hI ((hd.mono_set hsub).const_mul _)
            (isOpen_cube _ _).measurableSet hpt
      _ = (M + Real.sqrt n) * ∫ x in cube (0 : E n) (15 / 8), distSO (fderiv ℝ w x) := by
          rw [integral_const_mul]
      _ ≤ (M + Real.sqrt n) * delta w := by
          have hM0 : 0 ≤ M + Real.sqrt n := by
            have := supConst_nonneg (n := n) (1 / 8) (by norm_num)
            have : 0 ≤ ∫ x in cube (0 : E n) 2, fnorm (fderiv ℝ w x) :=
              setIntegral_nonneg hU.measurableSet fun _ _ => fnorm_nonneg _
            positivity
          refine mul_le_mul_of_nonneg_left ?_ hM0
          exact setIntegral_mono_set hd (Eventually.of_forall fun x => distSO_nonneg _)
            (Eventually.of_forall hsub)
  exact le_trans (le_trans h1 (mul_le_mul_of_nonneg_left h2
    (div_nonneg (lapBound_nonneg n) (by norm_num)))) (le_of_eq rfl)

omit hF in
lemma integrableOn_Hsq : IntegrableOn (Hsq w) (cube (0 : E n) (3 / 2)) := by
  have hU := isOpen_cube (0 : E n) 2
  have hcsub : ccube (0 : E n) (3 / 2) ⊆ cube (0 : E n) 2 := fun x hx i => by
    have := hx i
    simp only [PiLp.zero_apply, sub_zero] at this ⊢
    linarith
  have hcont : ContinuousOn (Hsq w) (ccube (0 : E n) (3 / 2)) := fun x hx =>
    (contDiffAt_Hsq hU hw (hcsub hx)).continuousAt.continuousWithinAt
  exact (hcont.integrableOn_compact (isCompact_ccube _ _)).mono_set (cube_subset_ccube _ _)

omit hw hF in
lemma term_le_Hsq (x : E n) (i j k : Fin n) : (pd k (pd j (comp w i)) x) ^ 2 ≤ Hsq w x := by
  unfold Hsq
  have h1 : ∀ i j, (pd k (pd j (comp w i)) x) ^ 2 ≤ ∑ k, (pd k (pd j (comp w i)) x) ^ 2 :=
    fun i j => Finset.single_le_sum (f := fun k => (pd k (pd j (comp w i)) x) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 : ∀ i, ∑ k, (pd k (pd j (comp w i)) x) ^ 2 ≤
      ∑ j, ∑ k, (pd k (pd j (comp w i)) x) ^ 2 := fun i =>
    Finset.single_le_sum (f := fun j => ∑ k, (pd k (pd j (comp w i)) x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, ∑ k, (pd k (pd j (comp w i)) x) ^ 2 ≤
      ∑ i, ∑ j, ∑ k, (pd k (pd j (comp w i)) x) ^ 2 :=
    Finset.single_le_sum (f := fun i => ∑ j, ∑ k, (pd k (pd j (comp w i)) x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact (h1 i j).trans ((h2 i).trans h3)

omit hF in
/-- **Sup bound for the Hessian**: `|D²w(y)|² ≤ C ∫_{(-3/2,3/2)ⁿ} |D²w|²` for `y ∈ (-5/4,5/4)ⁿ`. -/
lemma Hsq_le_integral [NeZero n] {y : E n} (hy : y ∈ cube (0 : E n) (5 / 4)) :
    Hsq w y ≤ n ^ 3 * hessSupConst n * ∫ x in cube (0 : E n) (3 / 2), Hsq w x := by
  have hU := isOpen_cube (0 : E n) 2
  have hsub : cube y (1 / 4) ⊆ cube (0 : E n) (3 / 2) := cube_subset_cube_of_mem hy (by norm_num)
  have hsub2 : cube (0 : E n) (3 / 2) ⊆ cube (0 : E n) 2 := cube_mono _ (by norm_num)
  have hHint := integrableOn_Hsq hw
  have hterm : ∀ i j k, (pd k (pd j (comp w i)) y) ^ 2 ≤
      hessSupConst n * ∫ x in cube (0 : E n) (3 / 2), Hsq w x := by
    intro i j k
    set h := pd k (pd j (comp w i)) with hh
    have hharm : InnerProductSpace.HarmonicOnNhd h (cube (0 : E n) 2) :=
      harmonicOnNhd_pd hU (harmonicOnNhd_pd hU (hw i) j) k
    have hharm' := hharm.mono ((hsub.trans hsub2))
    have hint : IntegrableOn (fun x => h x ^ 2) (cube y (1 / 4)) := by
      refine Integrable.mono' ((hHint.mono_set hsub)) ?_ (Eventually.of_forall fun x => ?_)
      · exact (hharm'.continuousOn.pow 2).aestronglyMeasurable (isOpen_cube _ _).measurableSet
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact term_le_Hsq x i j k
    have h1 := sq_le_integral_sq (by norm_num : (0 : ℝ) < 1 / 4) hharm' hint
    have h2 : ∫ x in cube y (1 / 4), h x ^ 2 ≤ ∫ x in cube (0 : E n) (3 / 2), Hsq w x := by
      calc ∫ x in cube y (1 / 4), h x ^ 2 ≤ ∫ x in cube y (1 / 4), Hsq w x :=
            setIntegral_mono_on hint (hHint.mono_set hsub) (isOpen_cube _ _).measurableSet
              fun x _ => term_le_Hsq x i j k
        _ ≤ _ := setIntegral_mono_set hHint (Eventually.of_forall fun x => Hsq_nonneg w x)
              (Eventually.of_forall hsub)
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left h2 hessSupConst_nonneg
  calc Hsq w y
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n,
        hessSupConst n * ∫ x in cube (0 : E n) (3 / 2), Hsq w x :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          hterm i j k
    _ = _ := by simp; ring

omit hw hF in
lemma sum_sq_le_Hsq (x : E n) (i j : Fin n) :
    ∑ k, (pd k (pd j (comp w i)) x) ^ 2 ≤ Hsq w x := by
  unfold Hsq
  have h2 : ∑ k, (pd k (pd j (comp w i)) x) ^ 2 ≤
      ∑ j, ∑ k, (pd k (pd j (comp w i)) x) ^ 2 :=
    Finset.single_le_sum (f := fun j => ∑ k, (pd k (pd j (comp w i)) x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact h2.trans (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, (pd k (pd j (comp w i)) x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))

omit hF in
/-- **Oscillation of `Dw`** on a convex subset of `Q` from a bound for `|D²w|²`. -/
lemma fnorm_fderiv_sub_le {s : Set (E n)} (hs : Convex ℝ s) (hsU : s ⊆ cube (0 : E n) 2)
    {B : ℝ} (hB : ∀ z ∈ s, Hsq w z ≤ B) {y y₀ : E n} (hy : y ∈ s) (hy₀ : y₀ ∈ s) :
    fnorm (fderiv ℝ w y - fderiv ℝ w y₀) ≤ n ^ 2 * Real.sqrt B * ‖y - y₀‖ := by
  have hU := isOpen_cube (0 : E n) 2
  have hent : ∀ i j, |(fderiv ℝ w y - fderiv ℝ w y₀) (e j) i| ≤ Real.sqrt B * ‖y - y₀‖ := by
    intro i j
    set g := pd j (comp w i) with hg
    have hgd : ∀ z ∈ s, DifferentiableAt ℝ g z := fun z hz =>
      differentiableAt_pd ((contDiffAt_of_comp hU hw (hsU hz) |> fun h =>
        (contDiffAt_euclidean.1 h i).of_le (by simp))) j
    have hb : ∀ z ∈ s, ‖fderiv ℝ g z‖ ≤ Real.sqrt B := fun z hz =>
      (norm_fderiv_le_pd (g := g) (z := z)).trans
        (Real.sqrt_le_sqrt ((sum_sq_le_Hsq z i j).trans (hB z hz)))
    have := hs.norm_image_sub_le_of_norm_fderiv_le hgd hb hy₀ hy
    have e1 : (fderiv ℝ w y - fderiv ℝ w y₀) (e j) i = g y - g y₀ := by
      simp only [sub_apply, PiLp.sub_apply]
      rw [fderiv_apply_eq_pd (differentiableAt_of_comp hU hw (hsU hy)),
        fderiv_apply_eq_pd (differentiableAt_of_comp hU hw (hsU hy₀))]
    rw [e1, ← Real.norm_eq_abs]
    exact this
  refine (fnorm_le_sum_abs _).trans ?_
  calc ∑ i, ∑ j, |(fderiv ℝ w y - fderiv ℝ w y₀) (e j) i|
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, Real.sqrt B * ‖y - y₀‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
    _ = _ := by simp; ring

end Basic

end Harmonic
end Rigidity
