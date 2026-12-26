/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SharpConditional
import SharpScale
import SharpAverage

/-! # Conditional quadratic bound on the largest atom -/

open Equiv Finset EightTrials CassonGauss ShuffleCS ExchangeMinor
open scoped BigOperators
namespace SharpTour
noncomputable section

/-- The same constant works for all dyadic grids in the stated range. -/
theorem grid_bound (m : ℕ) (hm : m = 1024) (α : ℝ) (hα : 0 < α) :
    ∃ E : ℝ, 0 < E ∧ ∀ {n K : ℕ}, (2:ℝ)^K ≤ 2*(n:ℝ)^2 →
      ∀ {C : Cross (Fin n)}, Reciprocal C → ∀ ω,
        α ≤ frequency C 102400 ω → ∀ tie,
          ∑ a ∈ range (2^K), height C ω tie K a ≤ E := by
  obtain ⟨η,A,hη,hA,hpack⟩ :=
    DyadicBridge.packing 102400 α (by decide) hα
  obtain ⟨B,hB,hscale⟩ := scales_aux A hA m hm.le
  obtain ⟨D,hD,hd⟩ := cost_exists hη
  have hd0 : 0 < D := zero_lt_one.trans_le hD
  refine ⟨sumCost D (2*B^2), ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg hd0 (mul_nonneg (by positivity)
      (tsum_nonneg fun _ => by positivity))
  intro n K hK C hr ω hω tie
  refine sum_levels _ hd0.le (by positivity) (fun i => (height_le _ _ _ _).trans hD)
    (all_levels hB hK _ ?_)
  intro L hL hs
  obtain ⟨hLN,hM,hδ,hδ',ha,hb,hc⟩ := hscale hL hs hK
  have hsub := hd (J := K) C ω tie hr hL hLN
  rw [← hm] at hsub
  have hp := hpack C ω (hL.trans_le hLN) hω K _ _ hM hδ hδ' ha hb
  exact le_trans (Nat.cast_le.mpr (card_le_card hsub)) (hp.trans hc)

theorem good (α : ℝ) (hα : 0 < α) :
    ∃ E : ℝ, 0 < E ∧ ∀ {n : ℕ}, 0 < n → ∀ {C : Cross (Fin n)}, Reciprocal C →
      ∀ (tie : Tie n), (∀ v, ∃ z : ℤ, tourSum C tie v = z) → ∀ u ω,
      α ≤ frequency C 102400 ω →
      conditionalMass C tie u ω ≤ E / (n:ℝ)^2 := by
  obtain ⟨E,hE,h⟩ := grid_bound 1024 rfl α hα
  refine ⟨E,hE,?_⟩
  intro n hn C hr tie hi u ω hω
  let K := (Nat.log 2 (n^2)).succ
  have hq : n^2 ≤ 2^K := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hb : (2:ℕ)^K ≤ 2 * n^2 := by
    rw [show K = Nat.log 2 (n^2) + 1 from rfl,pow_succ',mul_le_mul_iff_right₀ (by decide)]
    exact Nat.pow_log_le_self _ (by positivity)
  exact conditional hn hq C ω tie hi u (h (by exact_mod_cast hb) hr ω hω tie)

end
end SharpTour
