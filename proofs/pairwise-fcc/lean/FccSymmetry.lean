module

public import FccCharts

/-!
P26. The argument by restriction to a basis follows Tau Ceti's
`finite_isometry_of_forall_finite_vectorsOfNorm` in
`LinearAlgebra/IntegralLattice/PosDef/Finite.lean` at 0866f4ca.
Here all three scaled coordinate axes lie on a single shell in real space.
-/

public section

namespace Fcc

/-- Finiteness of the radius-√2 shell bounds the choices for the images of a basis. -/
theorem finiteSymmetries (h : {v ∈ lattice | ‖v‖ = Real.sqrt 2}.Finite) :
    {R : OrthogonalMap | R '' lattice = lattice}.Finite := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let axis := fun i => Real.sqrt 2 • b i
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have haxis (i : Fin 3) : axis i ∈ lattice := by
    refine ⟨Pi.single i 2, ?_, ?_⟩
    · simp [Pi.single_apply, even_two]
    · apply smul_right_injective Point hpos.ne'
      dsimp only [axis]
      rw [smul_inv_smul₀ hpos.ne', ← mul_smul, Real.mul_self_sqrt two_pos.le]
      apply PiLp.ext
      intro j
      by_cases hj : j = i <;>
        simp [b, grid, EuclideanSpace.basisFun_apply, Pi.single_apply, hj]
  let record := fun (R : OrthogonalMap) i => R (axis i)
  have htable : {f : Fin 3 → Point | ∀ i, f i ∈ lattice ∧ ‖f i‖ = Real.sqrt 2}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin 3 => {v ∈ lattice | ‖v‖ = Real.sqrt 2}) fun _ => h
  refine Set.Finite.of_injOn (f := record) ?_ ?_ htable
  · intro R hR i
    change R '' lattice = lattice at hR
    refine ⟨?_, ?_⟩
    · rw [← hR]
      exact Set.mem_image_of_mem R (haxis i)
    · change ‖R (axis i)‖ = Real.sqrt 2
      dsimp only [axis]
      rw [R.norm_map, norm_smul, b.norm_eq_one, Real.norm_eq_abs, abs_of_pos hpos, mul_one]
  · intro R _ S _ hRS
    have hb (i : Fin 3) : R (b i) = S (b i) := by
      apply smul_right_injective Point hpos.ne'
      simpa only [record, axis, map_smul] using congrFun hRS i
    apply LinearIsometryEquiv.ext
    intro x
    rw [← b.sum_repr x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hb i]

end Fcc
