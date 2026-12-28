module

public import FccCharts
import Mathlib.Geometry.Euclidean.EulerQuadrilateral
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum

/-! P12. Recover the centre and a basis of half-diagonals from octahedral distances. -/

public section

open EuclideanGeometry

namespace Fcc

/-- Euler's quadrilateral criterion identifies the common midpoint. The perpendicular
bisectors make the three half-diagonals an orthogonal basis. -/
theorem octaAxes (p q : Fin 3 → Point) (ho : ∀ i, dist (p i) (q i) = Real.sqrt 2)
    (he : ∀ i j, i ≠ j → dist (p i) (p j) = 1 ∧ dist (p i) (q j) = 1 ∧
      dist (q i) (p j) = 1 ∧ dist (q i) (q j) = 1) :
    ∃ (o : Point) (b : Module.Basis (Fin 3) ℝ Point), ∀ i, p i = o + b i ∧ q i = o - b i := by
  have hm (i : Fin 3) : midpoint ℝ (p 0) (q 0) = midpoint ℝ (p i) (q i) := by
    rcases eq_or_ne 0 i with hi | hi
    · rw [hi]
    obtain ⟨hpp, hpq, hqp, hqq⟩ := he 0 i hi
    apply (dist_sq_add_dist_sq_add_dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_iff_midpoint_eq
      (p 0) (p i) (q 0) (q i)).mp
    rw [hpp, dist_comm (p i) (q 0), hqp, hqq, dist_comm (q i) (p 0), hpq,
      ho 0, ho i, Real.sq_sqrt two_pos.le]
    norm_num
  let v := fun i => (⅟ (2 : ℝ)) • (p i - q i)
  have hv : LinearIndependent ℝ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      have hn : p i ≠ q i := dist_pos.mp (by rw [ho i]; exact Real.sqrt_pos.mpr two_pos)
      exact smul_ne_zero (by rw [invOf_eq_inv]; exact inv_ne_zero two_ne_zero) (sub_ne_zero.mpr hn)
    · intro i j hij
      obtain ⟨hpp, hpq, hqp, hqq⟩ := he j i hij.symm
      have hp : inner ℝ (p i - q i) (p j - q j) = 0 :=
        inner_vsub_vsub_of_dist_eq_of_dist_eq (hqq.trans hpq.symm) (hqp.trans hpp.symm)
      dsimp only [v]
      rw [real_inner_smul_left, real_inner_smul_right, hp, mul_zero, mul_zero]
  have hc : Fintype.card (Fin 3) = Module.finrank ℝ Point := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  refine ⟨midpoint ℝ (p 0) (q 0), basisOfLinearIndependentOfCardEqFinrank hv hc, ?_⟩
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank, hm i]
  dsimp only [v]
  constructor
  · rw [← left_sub_midpoint, add_sub_cancel]
  · rw [← midpoint_sub_right, sub_sub_cancel]

end Fcc
