import Rigidity.FJMAffine
import Rigidity.PiolaSplit
import FccRigidInput
import Mathlib.Analysis.Normed.Module.Connected

/-!
Pass from the squared weak-gradient estimate of Sergio Conti to the ambient
Fréchet derivative on a ball. The direction of differentiation is the first
index of the weak gradient and the column of the derivative matrix.
-/

open MeasureTheory Metric
open scoped NNReal

namespace Fcc
open Rigidity Rigidity.PiolaSplit Rigidity.TruncationSO Rigidity.CofDist

private theorem componentLpBall (a : Point) (t : ℝ) {v : Point → Point} {D : ℝ≥0}
    (hv : LipschitzWith D v) (j : Fin 3) :
    MemLp (fun x => v x j) 2 (volume.restrict (ball a t)) := by
  have : IsFiniteMeasure (volume.restrict (ball a t)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hj := lipschitzWith_component hv j
  refine MemLp.of_bound hj.continuous.aestronglyMeasurable (|v a j| + D * t)
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
  have h := (hj.dist_le_mul x a).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le D.coe_nonneg)
  rw [Real.dist_eq] at h
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans h)

private theorem entryLpBall (a : Point) (t : ℝ) {v : Point → Point} {D : ℝ≥0}
    (hv : LipschitzWith D v) (i j : Fin 3) :
    MemLp (fun x => toMat (fderiv ℝ v x) j i) 2 (volume.restrict (ball a t)) := by
  have : IsFiniteMeasure (volume.restrict (ball a t)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine MemLp.of_bound (measurable_fderiv_apply (v := v) j i).aestronglyMeasurable D
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_fderiv_apply_le hv x j i

private theorem jacobianEntries (v : Point → Point) (x : Point) :
    jacL (fun i j z => toMat (fderiv ℝ v z) j i) x = fderiv ℝ v x :=
  matL_toMat _

/-- Uniform squared Frobenius estimate for Lipschitz maps on balls
with fixed chart parameters. The constant precedes all choices of map. -/
theorem squaredBallEstimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Point) (t : ℝ), 0 < t →
      Sobolev.IsLipschitzSet 1 4 (ball a t) →
      ∀ (v : Point → Point) (D : ℝ≥0), LipschitzWith D v →
        ∃ Q : Point →L[ℝ] Point, Rigidity.IsRotation Q ∧
          (∫ z in ball a t, Rigidity.fnorm (fderiv ℝ v z - Q) ^ 2) ≤
            C * ∫ z in ball a t, Rigidity.distSO (fderiv ℝ v z) ^ 2 := by
  obtain ⟨C, hC, h⟩ := Rigidity.FJMAffine.fjm_rotation (n := 3) 1 4
  refine ⟨C, hC, ?_⟩
  intro a t ht hchart v D hv
  obtain ⟨Q, hQ, hb⟩ :=
    h (ball a t) hchart (isConnected_ball ht).isPreconnected v
      (fun i j x => toMat (fderiv ℝ v x) j i) (componentLpBall a t hv)
      (entryLpBall a t hv) (fun i j => lipschitz_hasWeakPartialDeriv isOpen_ball hv j i)
  exact ⟨Q, hQ, by simpa only [jacobianEntries] using hb⟩

end Fcc
