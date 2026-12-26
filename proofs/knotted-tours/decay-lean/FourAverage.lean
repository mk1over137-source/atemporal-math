/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourDecay

/-! # Four-window decay with an exceptional set -/

namespace FourWalk
open Trigap Finset
open scoped BigOperators

/-- Charge the full unit bound for each exceptional configuration. The
nonnegative cost may be any majorant of its indicator. -/
theorem average_decay {Ω : Type} [Fintype Ω] [Nonempty Ω] {g m : ℕ} {b t : ℝ}
    (ht : 0 < |b*t - (round (b*t) : ℝ)|)
    (hm : m = width |b*t - (round (b*t) : ℝ)|)
    (f : Ω → Input g m → ℝ) (bad : Ω → ℝ) (hbad : ∀ ω, 0 ≤ bad ω)
    (h : ∀ ω, Blocks b (f ω) ∨ 1 ≤ bad ω) :
    ‖𝔼 ω, 𝔼 x, phase (t * f ω x)‖ ≤ Real.exp (-(g:ℝ)/4294967296) + 𝔼 ω, bad ω := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  rw [← Fintype.expect_const (ι := Ω) (Real.exp _), ← expect_add_distrib]
  apply expect_le_expect
  intro ω _
  rcases h ω with hs | he
  · apply le_trans _ (le_add_of_nonneg_right (hbad ω))
    simpa only [Fintype.expect_const] using
      block_decay ht hm (fun _ : Unit => f ω) (fun _ => hs)
  · refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    refine (expect_le univ_nonempty fun x _ => ?_).trans
      (he.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
    exact (Complex.norm_exp_ofReal_mul_I _).le

end FourWalk
