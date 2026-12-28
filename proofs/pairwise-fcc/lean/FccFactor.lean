module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! P25. Linear factorization through the finite list of edge variations of one cell. -/

public section

namespace Fcc

/-- Choose test vectors once for the constraint map D. Each functional vanishing
on its kernel has coefficients given by evaluation on these vectors. A uniform
bound on the evaluations gives a uniform bound on total absolute mass. -/
theorem fixedConstraintTests {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (D : V →ₗ[ℝ] (ι → ℝ)) :
    ∃ u : ι → V, ∀ f : V →ₗ[ℝ] ℝ, D.ker ≤ f.ker →
      (∀ x : V, f x = ∑ i, f (u i) * D x i) ∧
      ∀ B : ℝ, (∀ i, |f (u i)| ≤ B) → (∑ i, |f (u i)|) ≤ Fintype.card ι * B := by
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨T, hT⟩ := s.exists_extend
  have lift (x : V) : D (T (D x)) = D x := by
    have hx : T (D x) = s (D.rangeRestrict x) := LinearMap.congr_fun hT (D.rangeRestrict x)
    rw [hx]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (D.rangeRestrict x))
  refine ⟨fun i => T (Pi.basisFun ℝ ι i), ?_⟩
  intro f hf
  constructor
  · intro x
    calc
      f x = f (T (D x)) :=
        LinearMap.sub_mem_ker_iff.mp (hf (LinearMap.sub_mem_ker_iff.mpr (lift x).symm))
      _ = ∑ i, f (T (Pi.basisFun ℝ ι i)) * D x i := by
        conv_lhs => rw [← (Pi.basisFun ℝ ι).sum_repr (D x)]
        simp only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr, mul_comm]
  · intro B hB
    simpa only [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ B (fun i _ => hB i)

end Fcc
