/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import FourBase
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Exact factorization of the moments of the product -/
namespace FourWalk
open scoped BigOperators
noncomputable section

private theorem factor {α β : Type} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    (𝔼 x : α × β, f x.1 * g x.2) = (𝔼 i, f i) * (𝔼 j, g j) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [← Finset.mul_expect,← Finset.expect_mul]

theorem product_moment (m r : ℕ) :
    (𝔼 w : Quad m, product w ^ r) = (𝔼 w : Sample m, walk w ^ r) ^ 4 := by
  let f : Sample m → ℝ := fun w => walk w ^ r
  let g : Sample m × Sample m → ℝ := fun w => f w.1 * f w.2
  let h : Sample m × Sample m × Sample m → ℝ := fun w => f w.1 * g w.2
  have e (w : Quad m) : product w ^ r = f w.1 * h w.2 := by
    simp [f,g,h,product,mul_pow,mul_assoc]
  simp_rw [e]
  rw [factor f h]
  unfold h
  rw [factor f g]
  unfold g
  rw [factor f f]
  unfold f
  ring

end
end FourWalk
