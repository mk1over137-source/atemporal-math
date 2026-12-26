/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import PlaneNull
import VertexMotion
import Mathlib.Topology.UnitInterval

/-! # Moving a finite system of vertices by small Lipschitz displacements

At time t each displacement is t times the prescribed final displacement.
The size threshold is a strict open condition on the target vertices.
-/

namespace StraightTour

open PlaneNull Filter
open scoped NNReal Topology

private theorem shift_bound {n : ℕ} (x y : Fin n → Point) (K : Fin n → ℝ≥0)
    (g : Fin n → Point → ℝ) (hg : ∀ i, LipschitzWith (K i) (g i)) (t : unitInterval) :
    LipschitzWith (∑ i, ‖y i - x i‖₊ * K i)
      (fun p => (t : ℝ) • ∑ i, g i p • (y i - x i)) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  refine (dist_smul_pair (t : ℝ) _ _).trans ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
  refine (mul_le_of_le_one_left dist_nonneg t.2.2).trans ?_
  rw [NNReal.coe_sum, Finset.sum_mul]
  apply dist_sum_sum_le_of_le
  intro i _
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm,
    NNReal.coe_mul, coe_nnNorm, mul_assoc, mul_comm (dist _ _)]
  exact mul_le_mul_of_nonneg_left ((hg i).dist_le_mul p q) (norm_nonneg _)

private theorem motion_fibres {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {K : ℝ≥0} {D : unitInterval → E → E} (hy : K < 1)
    (hl : ∀ t, LipschitzWith K (D t))
    (hc : Continuous (fun z : unitInterval × E => D z.1 z.2)) :
    ∃ M : unitInterval → E ≃ₜ E,
      Continuous (fun z : unitInterval × E => M z.1 z.2) ∧
      Continuous (fun z : unitInterval × E => (M z.1).symm z.2) ∧
      ∀ t p, M t p = p + D t p := by
  have hF : Continuous (fun z : unitInterval × E => z.2 + D z.1 z.2) :=
    (VertexMotion.ambient hy hl hc).continuous.snd
  have hI := VertexMotion.continuous_solve hy hl hc
  let M (t : unitInterval) : E ≃ₜ E := {
    toFun := fun p => p + D t p
    invFun := VertexMotion.solve hy hl t
    left_inv := VertexMotion.solve_add hy hl t
    right_inv := fun p => (sub_eq_iff_eq_add.mp (VertexMotion.solve_eq hy hl t p)).symm
    continuous_toFun := hF.comp ((continuous_const (y := t)).prodMk continuous_id)
    continuous_invFun := hI.comp ((continuous_const (y := t)).prodMk continuous_id) }

  exact ⟨M, hF, hI, fun _ _ => rfl⟩

/-- A small change in target vertices gives an ambient isotopy whose final
displacement interpolates the vertex displacements with the given weights. -/
theorem small_shift {n : ℕ} (x : Fin n → Point) (K : Fin n → ℝ≥0)
    (g : Fin n → Point → ℝ) (hg : ∀ i, LipschitzWith (K i) (g i)) :
    ∀ᶠ y : Fin n → Point in 𝓝 x, ∃ M : unitInterval → Point ≃ₜ Point,
      Continuous (fun z : unitInterval × Point => M z.1 z.2) ∧
      Continuous (fun z : unitInterval × Point => (M z.1).symm z.2) ∧
      (∀ p, M 0 p = p) ∧ ∀ p, M 1 p = p + ∑ i, g i p • (y i - x i) := by
  have hK : Continuous (fun y : Fin n → Point => ∑ i, ‖y i - x i‖₊ * K i) := by
    apply continuous_finsetSum
    exact fun i _ => ((continuous_apply i).sub continuous_const).nnNorm.mul continuous_const
  have hsmall : ∀ᶠ y in 𝓝 x, (∑ i, ‖y i - x i‖₊ * K i) < 1 :=
    hK.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hsmall] with y hy
  let D (t : unitInterval) (p : Point) := (t : ℝ) • ∑ i, g i p • (y i - x i)
  have hl : ∀ t, LipschitzWith (∑ i, ‖y i - x i‖₊ * K i) (D t) := shift_bound x y K g hg
  have hc : Continuous (fun z : unitInterval × Point => D z.1 z.2) := by
    refine (continuous_subtypeVal.comp continuous_fst).smul ?_
    apply continuous_finsetSum
    exact fun i _ => ((hg i).continuous.comp continuous_snd).smul continuous_const
  obtain ⟨M,hF,hI,hM⟩ := motion_fibres hy hl hc
  refine ⟨M, hF, hI, ?_, ?_⟩
  · intro p
    simp [hM, D]
  · intro p
    simp [hM, D]

end StraightTour
