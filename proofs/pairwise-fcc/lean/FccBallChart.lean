import Sobolev.LipschitzSet
import FccRigidInput

/-! Uniform graph charts for Euclidean balls in the domain convention of Conti's rigidity estimate.
Clipping the tangential radius extends the local graph to all of space. -/

open Metric
open scoped RealInnerProductSpace

namespace Fcc

/-- Projection along the unit normal to the tangent plane through zero. -/
private noncomputable def ballTangent (ν v : Point) : Point := v - ⟪ν, v⟫ • ν

/-- Translations along the normal leave the tangential component unchanged. -/
private theorem ballTangent_shift {ν : Point} (hν : ‖ν‖ = 1) (v : Point) (s : ℝ) :
    ballTangent ν (v + s • ν) = ballTangent ν v := by
  simp only [ballTangent, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hν, one_pow, mul_one, add_smul]
  abel

/-- The squared tangential and normal coordinates add up to the squared length. -/
private theorem ballTangent_sq {ν : Point} (hν : ‖ν‖ = 1) (v : Point) :
    ‖ballTangent ν v‖ ^ 2 = ‖v‖ ^ 2 - ⟪ν, v⟫ ^ 2 := by
  rw [ballTangent, norm_sub_sq_real, real_inner_smul_right, real_inner_comm ν v,
    norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Orthogonal projection does not increase length. -/
private theorem ballTangent_le {ν : Point} (hν : ‖ν‖ = 1) (v : Point) :
    ‖ballTangent ν v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [ballTangent_sq hν]
  exact sub_le_self _ (sq_nonneg _)

/-- The height function on the inner half of the tangential disk has slope at most one. -/
private theorem ballHeight_le {t r s : ℝ} (ht : 0 < t)
    (hr : 0 ≤ r) (hrt : r ≤ t / 2) (hs : 0 ≤ s) (hst : s ≤ t / 2) :
    |Real.sqrt (t ^ 2 - r ^ 2) - Real.sqrt (t ^ 2 - s ^ 2)| ≤ |r - s| := by
  let p := Real.sqrt (t ^ 2 - r ^ 2)
  let q := Real.sqrt (t ^ 2 - s ^ 2)
  have hr' : (t / 2) ^ 2 ≤ t ^ 2 - r ^ 2 := by
    nlinarith only [pow_le_pow_left₀ hr hrt 2, sq_nonneg t]
  have hs' : (t / 2) ^ 2 ≤ t ^ 2 - s ^ 2 := by
    nlinarith only [pow_le_pow_left₀ hs hst 2, sq_nonneg t]
  have ht' : t ≤ p + q := by
    have hp : t / 2 ≤ p := Real.le_sqrt_of_sq_le hr'
    have hq : t / 2 ≤ q := Real.le_sqrt_of_sq_le hs'
    linarith only [hp, hq]
  have he : (p - q) * (p + q) = (s - r) * (r + s) := by
    have hp : p ^ 2 = t ^ 2 - r ^ 2 := Real.sq_sqrt ((sq_nonneg _).trans hr')
    have hq : q ^ 2 = t ^ 2 - s ^ 2 := Real.sq_sqrt ((sq_nonneg _).trans hs')
    linarith only [hp, hq]
  apply (mul_le_mul_iff_left₀ (ht.trans_le ht')).mp
  calc
    |p - q| * (p + q) = |(p - q) * (p + q)| := by
      rw [abs_mul, abs_of_pos (ht.trans_le ht')]
    _ = |r - s| * (r + s) := by rw [he, abs_mul, abs_of_nonneg (add_nonneg hr hs), abs_sub_comm]
    _ ≤ |r - s| * (p + q) :=
      mul_le_mul_of_nonneg_left (by linarith only [hrt, hst, ht']) (abs_nonneg _)

/-- The clipped upper hemisphere is defined on all of space. -/
private noncomputable def ballGraph (a ν : Point) (t : ℝ) (y : Point) : ℝ :=
  ⟪ν, a⟫ + Real.sqrt (t ^ 2 - min ‖ballTangent ν (y - a)‖ (t / 2) ^ 2)

/-- Projection, clipping and the hemisphere height are all nonexpanding. -/
private theorem ballGraph_lipschitz (a : Point) {ν : Point} {t : ℝ} (hν : ‖ν‖ = 1)
    (ht : 0 < t) : LipschitzWith 1 (ballGraph a ν t) := by
  refine LipschitzWith.mk_one fun y z => ?_
  rw [Real.dist_eq, ballGraph, ballGraph, add_sub_add_left_eq_sub]
  have ht' : 0 ≤ t / 2 := by positivity
  refine (ballHeight_le ht (le_min (norm_nonneg _) ht') (min_le_right _ _)
    (le_min (norm_nonneg _) ht') (min_le_right _ _)).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (show |‖ballTangent ν (y - a)‖ - ‖ballTangent ν (z - a)‖| ≤
        dist (ballTangent ν (y - a)) (ballTangent ν (z - a)) by
      simpa only [dist_zero_right] using
        abs_dist_sub_le (ballTangent ν (y - a)) (ballTangent ν (z - a)) 0).trans ?_
    have he : ballTangent ν (y - a) - ballTangent ν (z - a) = ballTangent ν (y - z) := by
      simp only [ballTangent, inner_sub_right, sub_smul]
      abel
    rw [dist_eq_norm, dist_eq_norm, he]
    exact ballTangent_le hν _
  · rw [sub_self, abs_zero]
    exact dist_nonneg

/-- On the half-radius neighborhood of a boundary point, clipping is inactive and
the normal coordinate is positive. This selects the upper hemisphere. -/
private theorem ballGraph_iff {a ν x y : Point} {t : ℝ} (ht : 0 < t) (hν : ‖ν‖ = 1)
    (hx : x - a = t • ν) (hy : y ∈ ball x (t / 2)) :
    y ∈ ball a t ↔ ⟪ν, y⟫ < ballGraph a ν t y := by
  rw [mem_ball, dist_eq_norm] at hy
  have he : y - a = y - x + t • ν := by rw [← hx, sub_add_sub_cancel]
  have hr : ‖ballTangent ν (y - a)‖ ≤ t / 2 := by
    rw [he, ballTangent_shift hν]
    exact (ballTangent_le hν _).trans hy.le
  have hb : 0 ≤ ⟪ν, y - a⟫ := by
    have hc := (abs_le.mp (abs_real_inner_le_norm ν (y - x))).1
    rw [hν, one_mul] at hc
    rw [he, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
    linarith only [hc, hy, ht]
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) ht.le, ballGraph,
    min_eq_left hr, ← sub_lt_iff_lt_add', ← inner_sub_right, Real.lt_sqrt hb,
    ballTangent_sq hν]
  constructor <;> intro h <;> linarith only [h]

/-- Every positive-radius open ball has 1-Lipschitz charts of half its radius.
The chart constants in the rigidity estimate are independent of center and scale. -/
theorem uniformBallChart (a : Point) {t : ℝ} (ht : 0 < t) :
    Sobolev.IsLipschitzSet 1 4 (ball a t) := by
  refine ⟨isOpen_ball, t / 2, by positivity, ?_, ?_⟩
  · intro y hy z hz
    linarith only [dist_triangle_right y z a, mem_ball.mp hy, mem_ball.mp hz]
  intro x hx
  rw [frontier_ball a ht.ne', mem_sphere, dist_eq_norm] at hx
  let ν := t⁻¹ • (x - a)
  have hν : ‖ν‖ = 1 := by
    rw [show ν = t⁻¹ • (x - a) by rfl, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos ht, hx, inv_mul_cancel₀ ht.ne']
  have hxa : x - a = t • ν := (smul_inv_smul₀ ht.ne' _).symm
  refine ⟨ν, ballGraph a ν t, hν, ballGraph_lipschitz a hν ht, ?_, ?_⟩
  · intro y s
    rw [ballGraph, ballGraph, add_sub_right_comm, ballTangent_shift hν]
  ext y
  exact and_congr_right fun hy => ballGraph_iff ht hν hxa hy

end Fcc
