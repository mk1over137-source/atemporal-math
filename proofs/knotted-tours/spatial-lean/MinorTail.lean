/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorAverage
import SamplingPermutation

/-! # One-sided concentration on finite uniform permutations -/

namespace ExchangeMinor

open Equiv Finset Real
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] {f : Perm α → ℝ} {b : ℝ}

theorem conditional_exp (h : SwapBound f b) (t : ℝ) (x : Perm α) (s : Finset α) :
    mean s (fun y => exp (-(t * f y))) x ≤ exp (#s * (t*b)^2 / 2 - t * mean s f x) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [mean_empty]
  | @insert a s ha ih =>
    let u := insert a s
    have hs : s ⊆ u := subset_insert _ _
    let C := (#s : ℝ) * (t*b)^2 / 2
    calc
      _ = mean u (mean s (fun y => exp (-(t * f y)))) x := (iterated hs _ _).symm
      _ ≤ exp C * (𝔼 i ∈ fixes u, exp (-(t * mean s f (x*i)))) := by
        rw [mul_expect]
        refine expect_le_expect fun i _ => ?_
        rw [← exp_add,← sub_eq_add_neg]
        exact ih (x*i)
      _ ≤ exp C * exp ((t*b)^2/2 - t * mean u (mean s f) x) :=
        mul_le_mul_of_nonneg_left
          (finite_moment (fixes_nonempty u) (fun i => mean s f (x*i))
            (fun _ hi _ hj => mean_range h x hi hj) t) (exp_pos _).le
      _ = _ := by
        rw [iterated hs,← exp_add,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
        congr 1
        unfold C u
        ring

theorem permutation_exp (h : SwapBound f b) (t : ℝ) :
    (𝔼 x, exp (-(t * f x))) ≤ exp (Fintype.card α * (t*b)^2 / 2 - t * (𝔼 x, f x)) := by
  simpa only [mean_univ,card_univ] using conditional_exp h t 1 univ

variable {n : ℕ} {g : Perm (Fin n) → ℝ}

theorem tail_parameter (h : SwapBound g b) (a t : ℝ) (ht : 0 ≤ t) :
    BlockSampling.uniform {x | g x < a} ≤
      exp (n * (t*b)^2 / 2 - t * ((𝔼 x, g x) - a)) := by
  have upper := permutation_exp h t
  rw [Fintype.card_fin] at upper
  rw [show n * (t*b)^2 / 2 - t * ((𝔼 x, g x) - a) =
      n * (t*b)^2 / 2 - t * (𝔼 x, g x) - -(t*a) by ring,exp_sub,
    le_div_iff₀ (exp_pos _), BlockSampling.uniform,expect_mul]
  refine le_trans (expect_le_expect fun x _ => ?_) upper
  rw [Set.indicator_apply]
  split
  next hx =>
    rw [Pi.one_apply,one_mul,exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (le_of_lt hx) ht)
  next => rw [zero_mul]; exact (exp_pos _).le

/-- One-sided transposition inequality, with the constant used for uniform
permutations in the minor argument. -/
theorem permutation_lower_tail (h : SwapBound g b) (hn : 0 < n) (hb : 0 < b)
    {u : ℝ} (hu : 0 ≤ u) :
    BlockSampling.uniform {x | g x < (𝔼 y, g y) - u} ≤ exp (-(u^2 / (2*n*b^2))) := by
  let t := u / (n*b^2)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  refine (tail_parameter h _ t (by unfold t; positivity)).trans_eq ?_
  rw [sub_sub_cancel]
  congr 1
  unfold t
  field_simp
  ring

theorem exponential_bound (hn : 0 < n) {A ρ : ℝ} (ha : 0 < A)
    (h : SwapBound g (A / n)) (hr : 0 < ρ) (he : ρ ≤ 𝔼 x, g x) :
    BlockSampling.uniform {x | g x < ρ/2} ≤ exp (-(ρ^2 / (8*A^2)) * n) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 ≤ ρ / 2 := by positivity
  refine le_trans ?_ ((permutation_lower_tail h hn (by positivity) ht).trans_eq ?_)
  · apply expect_le_expect
    intro i _
    simp only [Set.indicator_apply,Pi.one_apply,Set.mem_ofPred_eq]
    split <;> split <;> linarith
  congr 1
  field_simp
  ring

end ExchangeMinor
