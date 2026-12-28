module

public import FccPoincarePieces
import FccCover
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! P20. A deterministic line estimate on a finite cover by closed affine pieces.
The estimate includes segments travelling along a shared face. -/

public section

open Finset MeasureTheory Metric
open scoped RealInnerProductSpace

namespace Fcc

/-- Cut the test segment into closed intervals on which one slope applies. -/
private theorem linePartition {U : Set Point} {f : Point → Point} {d : Point → ℝ}
    {x y : Point} (h : slopeCover U f d)
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap x y s ∈ U) :
    let L := AffineMap.lineMap (k := ℝ) x y
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧ ∀ i < n,
      t i ≤ t (i + 1) ∧ ∃ v : Point,
        f (L (t (i + 1))) - f (L (t i)) = (t (i + 1) - t i) • v ∧
        ∀ s ∈ Set.Icc (t i) (t (i + 1)), ‖v‖ ^ 2 ≤ ‖y - x‖ ^ 2 * d (L s) := by
  classical
  intro L
  obtain ⟨I, hc, ha⟩ := h
  let V (S : Finset Point) := Set.Icc (0 : ℝ) 1 ∩ L ⁻¹' convexHull ℝ (S : Set Point)
  let J := I.filter fun S => (V S).Nonempty
  have hV (S : Finset Point) (hS : S ∈ J) : V S = Set.Icc (sInf (V S)) (sSup (V S)) := by
    have hv : Convex ℝ (V S) :=
      (convex_Icc _ _).inter ((convex_convexHull _ _).affine_preimage L)
    apply eq_Icc_of_connected_compact (hv.isConnected (mem_filter.mp hS).2)
    exact isCompact_Icc.inter_right
      ((S.finite_toSet.isClosed_convexHull ℝ).preimage AffineMap.lineMap_continuous)
  have hv (s : ℝ) (h' : s ∈ Set.Icc 0 1) :
      ∃ S ∈ J, s ∈ Set.Icc (sInf (V S)) (sSup (V S)) := by
    obtain ⟨S, hS, hg⟩ := hc _ (hs s h')
    have hm : s ∈ V S := ⟨h', hg⟩
    have hj : S ∈ J := mem_filter.mpr ⟨hS, s, hm⟩
    exact ⟨S, hj, hV S hj ▸ hm⟩
  obtain ⟨n, t, h0, h1, ht⟩ := partitionClosedIntervals J _ _ zero_le_one hv
  refine ⟨n, t, h0, h1, ?_⟩
  intro i hi
  obtain ⟨hlt, S, hS, hsub⟩ := ht i hi
  rw [← hV S hS] at hsub
  obtain ⟨D, hD⟩ := ha S (mem_filter.mp hS).1
  refine ⟨hlt.le, D (y - x), ?_, ?_⟩
  · rw [(hD _ (hsub (Set.left_mem_Icc.mpr hlt.le)).2).2 _
      (hsub (Set.right_mem_Icc.mpr hlt.le)).2]
    simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_add_right_eq_sub,
      ← sub_smul, map_smul]
  intro s hs'
  refine (pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm _) 2).trans ?_
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (hD _ (hsub hs').2).1 (sq_nonneg _)

/-- Pair each incremental displacement with a fixed vector. The square penalty on the
fixed vector is charged in proportion to interval length. -/
private theorem intervalCharge (w v : Point) {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hf : IntervalIntegrable F volume a b) (hv : ∀ s ∈ Set.Icc a b, ‖v‖ ^ 2 ≤ F s) :
    2 * ⟪w, (b - a) • v⟫ ≤ (b - a) * ‖w‖ ^ 2 + ∫ s in a..b, F s := by
  have he := intervalIntegral.integral_mono_on hab intervalIntegrable_const hf hv
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  rw [real_inner_smul_right]
  have h : 2 * ⟪w, v⟫ ≤ ‖w‖ ^ 2 + ‖v‖ ^ 2 := by
    linarith [norm_sub_sq_real w v, sq_nonneg ‖w - v‖]
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)]

/-- Telescoping both the displacement and the interval integral recovers the squared
error along the entire chord. -/
private theorem sumCharges {n : ℕ} {t : ℕ → ℝ} (h0 : t 0 = 0) (h1 : t n = 1)
    {F : ℝ → ℝ} {P : ℝ → Point}
    (hi : ∀ i < n, IntervalIntegrable F volume (t i) (t (i + 1)))
    (h : ∀ i < n, t i ≤ t (i + 1) ∧ ∃ v : Point,
      P (t (i + 1)) - P (t i) = (t (i + 1) - t i) • v ∧
      ∀ s ∈ Set.Icc (t i) (t (i + 1)), ‖v‖ ^ 2 ≤ F s) :
    ‖P 1 - P 0‖ ^ 2 ≤ ∫ s in Set.Icc (0 : ℝ) 1, F s := by
  let w := P 1 - P 0
  have hj (i : ℕ) (him : i ∈ range n) :
      2 * (⟪w, P (t (i + 1))⟫ - ⟪w, P (t i)⟫) ≤
        (t (i + 1) - t i) * ‖w‖ ^ 2 + ∫ s in t i..t (i + 1), F s := by
    obtain ⟨hlt, v, hv, hb⟩ := h i (mem_range.mp him)
    rw [← inner_sub_right, hv]
    exact intervalCharge w v hlt (hi _ (mem_range.mp him)) hb
  have ht := sum_le_sum hj
  rw [← mul_sum, sum_range_sub (fun i => ⟪w, P (t i)⟫), sum_add_distrib, ← sum_mul,
    sum_range_sub, intervalIntegral.sum_integral_adjacent_intervals hi,
    h0, h1, ← inner_sub_right, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at ht
  change 2 * ⟪w, w⟫ ≤ _ at ht
  rw [real_inner_self_eq_norm_sq] at ht
  change ‖w‖ ^ 2 ≤ _
  linarith

/-- Every chord in the ball satisfies the integral estimate. The squared slope bound
may take its upper value at a shared face even when the derivative is undefined there. -/
theorem lineEnergy {a : Point} {t M : ℝ} {f : Point → Point} {d : Point → ℝ}
    (h : slopeCover (ball a t) f d) (hd : Measurable d)
    (hb : ∀ z, ‖d z‖ ≤ M) (x : Point) (hx : x ∈ ball a t)
    (y : Point) (hy : y ∈ ball a t) :
    ‖f x - f y‖ ^ 2 ≤ 4 * t ^ 2 *
      ∫ s in Set.Icc (0 : ℝ) 1, d ((1 - s) • x + s • y) := by
  let L := AffineMap.lineMap (k := ℝ) x y
  obtain ⟨n, τ, h0, h1, ht⟩ := linePartition h
    (fun _ hs => (convex_ball a t).lineMap_mem hx hy hs)
  have hi (b c : ℝ) : IntervalIntegrable (fun s => d (L s)) volume b c := by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound (by finiteness)
      (hd.comp AffineMap.lineMap_continuous.measurable).aestronglyMeasurable M ?_
    filter_upwards with s
    exact hb _
  have hs := sumCharges (P := fun s => f (L s)) (F := fun s => ‖y - x‖ ^ 2 * d (L s))
    h0 h1 (fun _ _ => (hi _ _).const_mul _) ht
  simp only [L, AffineMap.lineMap_apply_module, sub_self, zero_smul, one_smul, zero_add,
    sub_zero, add_zero, integral_const_mul] at hs
  rw [norm_sub_rev]
  have hn (s : ℝ) (hs' : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ d ((1 - s) • x + s • y) := by
    obtain ⟨I, hc, ha⟩ := h
    have hm := (convex_ball a t).lineMap_mem hx hy hs'
    rw [AffineMap.lineMap_apply_module] at hm
    obtain ⟨S, hS, hg⟩ := hc _ hm
    obtain ⟨D, hD⟩ := ha S hS
    exact (sq_nonneg _).trans (hD _ hg).1
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg measurableSet_Icc hn))
  have he : ‖y - x‖ ≤ 2 * t := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y x a, mem_ball.mp hx, mem_ball.mp hy]
  convert pow_le_pow_left₀ (norm_nonneg _) he 2 using 1
  ring

end Fcc
