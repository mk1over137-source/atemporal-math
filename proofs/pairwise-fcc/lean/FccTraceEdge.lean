module

public import FccTraceCell
public import FccNonlinear
import FccGrid
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! P28. Each bond difference is controlled by the gradient on its own open ball. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped Classical

namespace Fcc

/-- Residual displacement in the frame of a common rigid motion. -/
def residual (R : OrthogonalMap) (u : Point → Point) (z : Point) : Point := R.symm (u z) - z

/-- The squared operator norm in the chosen frame. -/
def gradCost (R : OrthogonalMap) (u : Point → Point) (z : Point) : ℝ :=
  ‖fderiv ℝ u z - R.toContinuousLinearEquiv.toContinuousLinearMap‖ ^ 2

private theorem pivot_dist {x y : Point} (h : ‖y - x‖ = 1) : dist x (pivot x y) = 1 / 4 := by
  rw [pivot, dist_self_add_right, norm_smul, h]
  norm_num

private theorem separatedPivots {x y a b : Point}
    (hx : x ∈ lattice) (hy : y ∈ lattice) (ha : a ∈ lattice) (hb : b ∈ lattice)
    (h : ‖y - x‖ = 1) (h' : ‖b - a‖ = 1) (hne : s(x, y) ≠ s(a, b)) :
    Disjoint (ball (pivot x y) (1 / 8)) (ball (pivot a b) (1 / 8)) := by
  apply (disjoint_ball_ball_iff (by norm_num) (by norm_num)).mpr
  by_cases he : x = a
  · subst a
    have hn : y ≠ b := fun e => hne (by rw [e])
    have hm := norm_vec_ge_one ⟨_, sub_mem_lattice hy hb, sub_ne_zero.mpr hn⟩
    rw [pivot, pivot, dist_add_left, dist_smul₀, dist_sub_right, dist_eq_norm]
    norm_num
    linarith
  have hg : 1 ≤ dist x a := by
    rw [dist_eq_norm]
    exact norm_vec_ge_one ⟨_, sub_mem_lattice hx ha, sub_ne_zero.mpr he⟩
  linarith [dist_triangle4_right x a (pivot x y) (pivot a b), pivot_dist h, pivot_dist h']

private theorem affineBound {F : Finset Point} {u : Point → Point} (hu : affinePiece u F)
    {x y : Point} (hx : x ∈ F) (hy : y ∈ F) (hd : ‖y - x‖ = 1)
    {z : Point} {t : ℝ} (hb : ball z t ⊆ convexHull ℝ (F : Set Point))
    (R : OrthogonalMap) (q : Point) (hq : q ∈ ball z t) :
    edgeLength (residual R u) s(x, y) ^ 2 ≤ gradCost R u q := by
  obtain ⟨A, b, ha⟩ := hu
  let D := A.toContinuousLinearMap
  have ht : HasFDerivAt u D q := by
    apply (D.hasFDerivAt.const_add b).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hq] with w hw
    exact ha w (hb hw)
  rw [gradCost, ht.fderiv, pairLength, dist_eq_norm]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hh := (D - R.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (y - x)
  rw [hd, mul_one] at hh
  rw [← R.norm_map (residual R u y - residual R u x), residual, residual, map_sub,
    map_sub, map_sub, R.apply_symm_apply, R.apply_symm_apply,
    ha _ (subset_convexHull ℝ _ hy), ha _ (subset_convexHull ℝ _ hx), sub_sub_sub_comm,
    add_sub_add_left_eq_sub, ← map_sub, ← map_sub]
  exact hh

private theorem traceCellInside {T r : ℝ} (hr : 1 < r) (ht : 40 * r ≤ T)
    {F : Finset Point} (hc : unitClique F) (hl : (F : Set Point) ⊆ lattice)
    {x : Point} (hx : x ∈ F) (hn : ‖x‖ ≤ 5 / 2 * r) :
    (F : Set Point) ⊆ latticePatch (6 * T + 2) := by
  intro y hy
  refine ⟨hl hy, mem_ball.mpr ?_⟩
  have h : dist y x ≤ 1 := by
    rcases eq_or_ne y x with rfl | he
    · simp
    exact (hc _ hy _ hx he).le
  rw [← dist_zero_right] at hn
  linarith [dist_triangle y x 0]

/-- Any finite set of short bonds in the inner region has disjoint test balls.
The radius is independent of the common rotation, length scale and deformation. -/
theorem traceBalls :
    ∃ t : ℝ, 0 < t ∧ ∀ {α T C r : ℝ} {X : Finset Point} {u : Point → Point},
    1 < r → 40 * r ≤ T → construction α T C X u →
    ∀ (R : OrthogonalMap) (E : Finset Edge),
    (∀ e ∈ E, unitBond e ∧ ∀ w ∈ e, ‖w‖ ≤ 5 / 2 * r) →
    ∃ z : Edge → Point, (∀ e ∈ E, ball (z e) t ⊆ ball (0 : Point) (4 * r)) ∧
      ((E : Set Edge).Pairwise fun e f => Disjoint (ball (z e) t) (ball (z f) t)) ∧
        ∀ e ∈ E, ∀ q ∈ ball (z e) t, edgeLength (residual R u) e ^ 2 ≤ gradCost R u q := by
  obtain ⟨t, ht, hball⟩ := edgeBall
  refine ⟨t, ht, ?_⟩
  intro α T C r X u hr hT hu R E he
  have edge (e) (h : e ∈ E) := (he e h).1
  unfold unitBond at edge
  choose! x hx y hy hd hf using edge
  have data (e) (h : e ∈ E) := hball _ (hx e h) _ (hy e h) (hd e h)
  choose! F z hn hc hl hx' hy' hs using data
  have hm (e) (h : e ∈ E) : ‖x e‖ ≤ 5 / 2 * r :=
    (he e h).2 _ ((congrArg (fun a : Edge => x e ∈ a) (hf e h)).mpr (by simp))
  refine ⟨z, ?_, ?_, ?_⟩
  · intro e h q hq
    have hp := mem_ball.mp (hs e h hq).2
    have hd' := pivot_dist (hd e h)
    rw [dist_comm] at hd'
    have hm' := hm e h
    rw [← dist_zero_right] at hm'
    exact mem_ball.mpr (by linarith [dist_triangle4 q (pivot (x e) (y e)) (x e) 0])
  · intro e h f k hne
    have hh := separatedPivots (hx e h) (hy e h) (hx f k) (hy f k) (hd e h) (hd f k)
      (by rwa [← hf e h, ← hf f k])
    exact hh.mono (fun q hq => (hs e h hq).2) (fun q hq => (hs f k hq).2)
  intro e h
  have hg := traceCellInside hr hT (hc e h) (hl e h) (hx' e h) (hm e h)
  have ha := (hu.2.2.2.2.1 _ (.inl ⟨hn e h, hc e h⟩) hg).1.1 (hn e h)
  intro q hq
  rw [hf e h]
  exact affineBound ha (hx' e h) (hy' e h) (hd e h) (fun _ hh => (hs e h hh).1) R q hq

end Fcc
