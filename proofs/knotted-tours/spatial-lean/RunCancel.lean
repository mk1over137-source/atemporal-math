/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import RunSquare
import RunFlip

/-! # A term vanishes in expectation when a marked edge occurs alone -/

open Finset Equiv PlaneNull TourObservable
open scoped BigOperators
namespace StraightTour
noncomputable section
variable {n : ℕ} (p : Marks n) (x : Fin n → Point)

theorem isolated_zero (hi : ∃ i, Isolated p i) : termMean x p = 0 := by
  obtain ⟨⟨b,i⟩,h⟩ := hi
  refine mean_zero x p (p (b,i)) ?_
  intro y
  have hu : ∀ j, i ≠ j → p (b,i) ≠ p (b,j) :=
    fun j hj => (h (b,j) (by simp [hj])).1
  have hn := contribution_neg (fun j => p (b,j)) (sides p y b) i hu
  cases b
  · rw [term8,term8,sides_same p y h,sides_other p y h (by decide : false ≠ true)]
    rw [hn,Int.cast_neg,neg_mul]
  · rw [term8,term8,sides_same p y h,sides_other p y h (by decide : true ≠ false)]
    rw [hn,Int.cast_neg,mul_neg]

theorem term_le (y : Fin n → Point) : term8 p y ≤ 1 := by
  have hu (b : Bool) : |(contribution (fun j => p (b,j)) (sides p y b) : ℝ)| ≤ 1 := by
    exact_mod_cast contribution_bound _ _
  have h := mul_le_mul (hu false) (hu true) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at h
  exact (le_abs_self _).trans h

open scoped Classical in
theorem second_le :
    (𝔼 ω : Perm (Fin n), (arrows (x ∘ ω) : ℝ)^2) ≤
      (#{s : Marks n | ¬∃ i, Isolated s i} : ℝ) := by
  rw [square_mean,← sum_boole]
  refine sum_le_sum fun s _ => ?_
  split
  · exact expect_le univ_nonempty fun ω _ => term_le _ _
  · next h => exact (isolated_zero s x (not_not.mp h)).le

end
end StraightTour
