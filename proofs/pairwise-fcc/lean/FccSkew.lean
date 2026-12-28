module

public import FccCharts

/-! P12. Extend the skew identity from a basis by real bilinearity. -/

public section

namespace Fcc

/-- Vanishing of the symmetric part on the basis determines the quadratic form. -/
theorem skewBasis (b : Module.Basis (Fin 3) ℝ Point) (v : Fin 3 → Point)
    (h : ∀ i j, inner ℝ (b i) (v j) + inner ℝ (b j) (v i) = 0) :
    ∀ z, inner ℝ z ((b.constr ℝ v) z) = 0 := by
  intro z
  let a := b.repr z
  let f := fun (i j : Fin 3) => a i * (a j * inner ℝ (b j) (v i))
  have hf : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [eq_neg_of_add_eq_zero_left (h j i)]
    ring
  have hs : (∑ i, ∑ j, f i j) = 0 := by linarith
  calc
    _ = inner ℝ (∑ i, a i • b i) ((b.constr ℝ v) (∑ i, a i • b i)) := by
      rw [show (∑ i, a i • b i) = z from b.sum_repr z]
    _ = 0 := by
      simp only [map_sum, map_smul, Module.Basis.constr_basis, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right]
      exact hs

end Fcc
