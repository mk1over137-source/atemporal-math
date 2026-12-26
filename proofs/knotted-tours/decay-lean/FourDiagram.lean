/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourExpansion
import FourAverage
import FourExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exponential diagram bound when at least half the groups survive -/

open Trigap
open scoped BigOperators
namespace FourWalk

private theorem diagram_losses {g k : ℕ} (hk : g ≤ 2*k) :
    Real.exp (-(k : ℝ)/4294967296) + (11/16 : ℝ)^g ≤
      2 * Real.exp (-(1/8589934592) * g) := by
  rw [two_mul]
  apply add_le_add
  · rw [Real.exp_le_exp]
    have h : (g : ℝ) ≤ 2*k := by exact_mod_cast hk
    linarith only [h]
  · rw [mul_comm (-(1/8589934592 : ℝ)), Real.exp_natCast_mul]
    apply pow_le_pow_left₀ (by norm_num)
    linarith only [Real.add_one_le_exp (-(1/8589934592))]

/-- The constants are uniform in the sample space, frequency, diagram size
and number of retained groups. The exceptional cost is averaged before
the lower bound on the number of retained groups is used. -/
theorem diagram_decay {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {g k m n : ℕ} {b t : ℝ},
    0 < |b*t - (round (b*t) : ℝ)| → 0 < n →
    g = ⌊b₀ * ((n : ℝ)^2 * |b*t - (round (b*t) : ℝ)|) ^ (1/6 : ℝ)⌋₊ →
    g ≤ 2*k → m = width |b*t - (round (b*t) : ℝ)| →
    ∀ (f : Ω → Input k m → ℝ) (bad : Ω → ℝ), (∀ ω, 0 ≤ bad ω) →
    (∀ ω, Expansion b (f ω) ∨ 1 ≤ bad ω) →
    (𝔼 ω, bad ω) ≤ (11/16 : ℝ)^g →
    ‖𝔼 ω, 𝔼 x, phase (t * f ω x)‖ ≤
      C * Real.exp (-d * ((n : ℝ)^2 * |b*t - (round (b*t) : ℝ)|) ^ (1/6 : ℝ)) := by
  let a : ℝ := 1/8589934592
  have ha : 0 < a := by unfold a; positivity
  refine ⟨2 * Real.exp a, a * b₀, by positivity, mul_pos ha hb₀, ?_⟩
  intro Ω _ _ g k m n b t ht _ hg hk hm f bad hbad hf hb
  have h₁ := average_decay ht hm f bad hbad (fun ω => (hf ω).imp_left Expansion.blocks)
  refine h₁.trans ((add_le_add_right hb _).trans ((diagram_losses hk).trans ?_))
  rw [hg, neg_mul_eq_neg_mul, mul_assoc (-a)]
  exact of_floor (by norm_num : (0 : ℝ) < 2) ha _

end FourWalk
