import FccPoincarePieces
import FccCover
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! The segment argument adapts FccPoincareLine.linePartition to retain the chord length. -/

open Finset Metric
open scoped NNReal

namespace Fcc

/-- A common Lipschitz bound on a finite polytope cover controls the whole chord,
including any subinterval contained in a shared face. -/
private theorem piecewiseChordBound {I : Finset (Finset Point)} {u : Point → Point} {M : ℝ≥0}
    (ha : ∀ S ∈ I, LipschitzOnWith M u (convexHull ℝ (S : Set Point))) {x y : Point}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ S ∈ I,
      AffineMap.lineMap x y s ∈ convexHull ℝ (S : Set Point)) :
    dist (u x) (u y) ≤ M * dist x y := by
  classical
  let L := AffineMap.lineMap (k := ℝ) x y
  let V (S : Finset Point) := Set.Icc (0 : ℝ) 1 ∩ L ⁻¹' convexHull ℝ (S : Set Point)
  let J := I.filter fun S => (V S).Nonempty
  have hV (S : Finset Point) (hS : S ∈ J) : V S = Set.Icc (sInf (V S)) (sSup (V S)) := by
    have hv : Convex ℝ (V S) :=
      (convex_Icc _ _).inter ((convex_convexHull _ _).affine_preimage L)
    apply eq_Icc_of_connected_compact (hv.isConnected (mem_filter.mp hS).2)
    exact isCompact_Icc.inter_right
      ((S.finite_toSet.isClosed_convexHull ℝ).preimage AffineMap.lineMap_continuous)
  have cover (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
      ∃ S ∈ J, s ∈ Set.Icc (sInf (V S)) (sSup (V S)) := by
    obtain ⟨S, hS, hg⟩ := hc s hs
    have hm : s ∈ V S := ⟨hs, hg⟩
    have hj : S ∈ J := mem_filter.mpr ⟨hS, s, hm⟩
    exact ⟨S, hj, hV S hj ▸ hm⟩
  obtain ⟨n, t, h0, h1, ht⟩ := partitionClosedIntervals J _ _ zero_le_one cover
  have step {i : ℕ} (hi : i < n) :
      dist (u (L (t i))) (u (L (t (i + 1)))) ≤ M * ((t (i + 1) - t i) * dist x y) := by
    obtain ⟨hlt, S, hS, hsub⟩ := ht i hi
    rw [← hV S hS] at hsub
    have H := (ha S (mem_filter.mp hS).1).dist_le_mul _ (hsub (Set.left_mem_Icc.mpr hlt.le)).2
      _ (hsub (Set.right_mem_Icc.mpr hlt.le)).2
    simpa only [L, dist_lineMap_lineMap, Real.dist_eq, abs_sub_comm (t i),
      abs_of_pos (sub_pos.mpr hlt)] using H
  have H := dist_le_range_sum_of_dist_le (f := fun i => u (L (t i))) n
    (d := fun i => M * ((t (i + 1) - t i) * dist x y)) step
  rw [← mul_sum, ← sum_mul, sum_range_sub] at H
  simpa [L, h0, h1] using H

/-- Extend a continuous map affine on a finite polytope cover of a ball to a globally
Lipschitz map. The extension need only agree on the open ball. -/
theorem extendPieces {a : Point} {t : ℝ} {u : Point → Point} (ht : 0 < t)
    (hu : finitePieces a t u) :
    ∃ D : ℝ≥0, ∃ v : Point → Point, LipschitzWith D v ∧ Set.EqOn u v (ball a t) := by
  obtain ⟨I, hi, hc⟩ := hu.2
  obtain ⟨S, hS, _⟩ := hc a (mem_ball_self ht)
  unfold affinePiece at hi
  choose! A b ha using hi
  let N (T : Finset Point) := ‖(A T).toContinuousLinearMap‖₊
  let M := I.sup' ⟨S, hS⟩ N
  have hpiece (T) (hT : T ∈ I) : LipschitzOnWith M u (convexHull ℝ (T : Set Point)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [ha T hT x hx, ha T hT y hy, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub,
      dist_eq_norm]
    exact ((A T).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (show (N T : ℝ) ≤ M from NNReal.coe_le_coe.mpr (le_sup' N hT))
        (norm_nonneg _))
  have h : LipschitzOnWith M u (ball a t) := by
    apply LipschitzOnWith.of_dist_le_mul
    exact fun x hx y hy => piecewiseChordBound hpiece fun _ hs =>
      hc _ ((convex_ball a t).lineMap_mem hx hy hs)
  exact ⟨_, h.extend_finite_dimension⟩

end Fcc
