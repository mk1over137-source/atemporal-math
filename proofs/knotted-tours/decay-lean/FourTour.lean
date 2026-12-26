/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The exponent 1/22 for finite experiments with a window expansion

The expansion and the exceptional cost are hypotheses. The manuscript proves
them for straight tours. No tour occurs in this file.
-/

namespace FourWalk
open Trigap
open scoped BigOperators

/-- The chosen width fits within the available budget for each group. -/
theorem tour_capacity {n g : ℕ} {t : ℝ} (hn : 0 < n) (ht : 0 < |t - (round t : ℝ)|)
    (hx : g = ⌊((n : ℝ)^2 * |t - (round t : ℝ)|) ^ (1/22 : ℝ)⌋₊) :
    width |t - (round t : ℝ)| * g^11 ≤ n := by
  let z := (n : ℝ)^2 * |t - (round t : ℝ)|
  have hz : 0 ≤ z := mul_nonneg (sq_nonneg _) ht.le
  have hg : (g : ℝ) ≤ z ^ (1/22 : ℝ) := hx ▸ Nat.floor_le (Real.rpow_nonneg hz _)
  have h : (g : ℝ)^22 ≤ z := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hg 22).trans_eq ?_
    rw [← Real.rpow_mul_natCast hz]
    norm_num
  exact_mod_cast capacity (r := 11) hn ht (abs_sub_round t) h

/-- The error estimate for exceptional groups and the signed four-window
expansion give a uniform stretched exponential bound at every nonresonant
frequency admitting at least one group. -/
theorem tour_decay {c : ℝ} (hc : 0 < c) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {g m n : ℕ} {t : ℝ},
    0 < n → 0 < |t - (round t : ℝ)| →
    m = width |t - (round t : ℝ)| → 0 < g →
    g = ⌊((n : ℝ)^2 * |t - (round t : ℝ)|) ^ (1/22 : ℝ)⌋₊ →
    ∀ (f : Ω → Input g m → ℝ) (bad : Ω → ℝ), (∀ ω, 0 ≤ bad ω) →
    (∀ ω, Expansion 1 (f ω) ∨ 1 ≤ bad ω) →
    (𝔼 ω, bad ω) ≤ 4*(g:ℝ)*Real.exp (-c*n/(g:ℝ)^10) →
    ‖𝔼 ω, 𝔼 v, phase (t * f ω v)‖ ≤
      C * Real.exp (-d * ((n : ℝ)^2 * |t - (round t : ℝ)|) ^ (1/22 : ℝ)) := by
  obtain ⟨C,d,hC,hd,h⟩ := window_decay hc
  refine ⟨C,d,hC,hd,?_⟩
  intro Ω _ _ g m n t hn ht hm hg hx f bad hbad hf hb
  have hr : g^11 ≤ n :=
    (Nat.le_mul_of_pos_left _ (width_pos _)).trans (tour_capacity hn ht hx)
  exact h (b := 1) (t := t) (r := 10) (by simpa using ht) (by simpa using hm)
    hg hx hr f bad hbad hf hb

end FourWalk
