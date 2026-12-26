/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleCS

/-! # Two groups of swaps and the triangular mixed coefficient -/
open Trigap ShuffleCS Finset
open scoped BigOperators
namespace Adjacency
noncomputable section

/-- A single vector of swaps. -/
abbrev Swaps (r : ℕ) := Fin r → Bool

/-- Two vectors of swaps. -/
abbrev Input (r : ℕ) := Fin 2 → Swaps r

/-- Independent copies for two-fold Cauchy–Schwarz. -/
abbrev Both (r : ℕ) := Fin 2 → Swaps r × Swaps r

/-- Regroup the two copies as paired bit variables. -/
def regroup (r : ℕ) : Both r ≃ Bits (Fin r) × Bits (Fin r) :=
  let pair := (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => Bool) (fun _ => Bool)).symm
  (piFinTwoEquiv (fun _ => Swaps r × Swaps r)).trans (Equiv.prodCongr pair pair)

variable {r : ℕ}

/-- The full mixed difference in the two independent groups. -/
def Mixed (f : Input r → ℝ) (a : Fin r → Fin r → ℝ) : Prop :=
  ∀ p : Both r, cube (X := fun _ : Fin 2 => Swaps r) f p =
    ∑ j, (∑ i, a i j * diff ((p 0).1 i,(p 0).2 i)) * diff ((p 1).1 j,(p 1).2 j)

private def column (a : Fin r → Fin r → ℝ) (t : ℝ) (u : Bits (Fin r)) (j : Fin r) : ℝ :=
  t * ∑ i, a i j * diff (u i)

variable {f : Input r → ℝ} {a : Fin r → Fin r → ℝ}

private theorem average (hf : Mixed f a) (t : ℝ) :
    (𝔼 p : Both r, phase (t * cube (X := fun _ : Fin 2 => Swaps r) f p)) =
    ((𝔼 u, Trigap.product (column a t u) : ℝ) : ℂ) := by
  calc
    _ = 𝔼 q : Bits (Fin r) × Bits (Fin r), phase (lin (column a t q.1) q.2) := by
      apply Fintype.expect_equiv (regroup r)
      intro p
      rw [hf p,Finset.mul_sum]
      simp only [lin,column,← mul_assoc]
      rfl
    _ = _ := by
      rw [← Finset.univ_product_univ,Finset.expect_product]
      simp_rw [phase_lin]
      simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
        Complex.ofReal_natCast]

theorem fourth (hf : Mixed f a) (t : ℝ) :
    ‖𝔼 x, phase (t * f x)‖ ^ 4 ≤
      𝔼 u : Bits (Fin r), ∏ j, factor (t * ∑ i, a i j * diff (u i)) := by
  obtain ⟨v,hv,he⟩ := decouple (X := fun _ : Fin 2 => Swaps r) (by decide)
    (fun _ : Unit => f) t
  rw [Finset.expect_const univ_nonempty] at hv he
  rw [average hf, Complex.ofReal_inj] at he
  exact hv.trans_eq he.symm

end
end Adjacency
