/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import RunSides

/-! # Expanding the square into terms indexed by eight edge positions -/

open Function Equiv PlaneNull TourObservable CassonGauss Finset
open scoped BigOperators
namespace StraightTour
noncomputable section
variable {n : ℕ}

/-- Index the two summands of a product by a single function. -/
def markPair : Marks n ≃ Tuple n × Tuple n where
  toFun p := (fun j => p (false,j),fun j => p (true,j))
  invFun z i := if i.1 then z.2 i.2 else z.1 i.2
  left_inv p := by funext ⟨b,j⟩; cases b <;> rfl
  right_inv _ := rfl

/-- Product before averaging over the permutation. -/
def term8 (p : Marks n) (x : Fin n → Point) : ℝ :=
  (contribution (fun j => p (false,j)) (sides p x false) : ℝ) *
  (contribution (fun j => p (true,j)) (sides p x true) : ℝ)

theorem square (x : Fin n → Point) : (arrows x : ℝ)^2 = ∑ p : Marks n, term8 p x := by
  let a (i : Tuple n) := (contribution i (fun k => side x (i k)) : ℝ)
  have ha : (arrows x : ℝ) = ∑ i, a i := by
    rw [arrows,Int.cast_sum]
    rfl
  rw [ha,pow_two,sum_mul_sum]
  refine Eq.trans (Fintype.sum_prod_type (fun z : Tuple n × Tuple n => a z.1 * a z.2)).symm ?_
  exact (markPair.sum_comp (fun z => a z.1 * a z.2)).symm

/-- One term in the second moment, averaged over all tours. -/
def termMean (x : Fin n → Point) (p : Marks n) : ℝ :=
  𝔼 ω : Perm (Fin n), term8 p (x ∘ ω)

theorem square_mean (x : Fin n → Point) :
    (𝔼 ω : Perm (Fin n), (arrows (x ∘ ω) : ℝ)^2) = ∑ p, termMean x p := by
  simp only [square,termMean,expect_sum_comm]

theorem mean_zero (x : Fin n → Point) (p : Marks n) (i : Fin n)
    (h : ∀ y, term8 p (y ∘ endpoints i) = - term8 p y) :
    termMean x p = 0 := by
  have he : termMean x p = 𝔼 ω : Perm (Fin n), -term8 p (x ∘ ω) := by
    symm
    apply Fintype.expect_equiv (Equiv.mulRight (endpoints i))
    intro ω
    exact (h (x ∘ ω)).symm
  have hn : termMean x p = -termMean x p := by
    simpa only [termMean,Fintype.expect_eq_sum_div_card,sum_neg_distrib,neg_div] using he
  linarith

end
end StraightTour
