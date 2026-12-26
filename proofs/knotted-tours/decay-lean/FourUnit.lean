/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # A uniform deficit for four single-step walks

The particular sample having four positive increments has probability 1/256.
The other terms only need the upper bound one. -/

namespace FourWalk

open Real Finset
open scoped BigOperators

private theorem phase_one {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1/2) :
    cos (2 * π * u) ≤ 1 - 8*u^2 := by
  have hp : 0 ≤ 2*u := by positivity
  have hs := le_sin_mul hp (by linarith)
  rw [show π / 2 * (2*u) = π*u by ring] at hs
  rw [mul_assoc,cos_two_mul_eq_one_sub]
  linarith only [pow_le_pow_left₀ hp hs 2]

theorem T_one {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1/2) :
    T 1 u ≤ 1 - u^2/32 := by
  let w : Sample 1 := fun _ => (true,false)
  let a : Quad 1 := (w,w,w,w)
  have he : product a = 1 := by simp [product,a,w,walk,delta]
  have hc : Fintype.card (Quad 1) = 256 := by
    norm_num [Quad,Sample,Pair,Fintype.card_fun]
  calc
    T 1 u ≤ 𝔼 v : Quad 1, (1 - if v = a then 8*u^2 else 0) := by
      refine expect_le_expect fun v _ => ?_
      by_cases h : v = a
      · rw [ite_eq_left h,h,he,mul_one]
        exact phase_one hu hh
      rw [ite_eq_right h,sub_zero]
      exact cos_le_one _
    _ = 1 - u^2/32 := by
      rw [expect_sub_distrib,expect_const univ_nonempty,Fintype.expect_eq_sum_div_card,hc]
      simp only [Fintype.sum_ite_eq']
      push_cast
      ring

end FourWalk
