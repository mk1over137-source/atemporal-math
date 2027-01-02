/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceData

@[expose] public section

/-!
# The depth already paid for by the first split
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem width_inverse {d : ℝ} (hd : 0 < d) : width (-2 * log d) = d := by
  rw [width, show -(-2 * log d) / 2 = log d by ring, exp_log hd]

theorem firstSplit.depth {ν : Measure Circle} {m : ℕ} {Q : (Fin (m + 1) → Circle) → ℝ}
    {d B X : ℝ} (h : firstSplit ν Q d B) (hd : 0 < d) (hb : B ≤ width X) :
    ∃ x : ℝ, X ≤ x ∧ width x = d := by
  obtain ⟨S, q, w, -, -, hq, -, -, ht⟩ := h
  have h₀ : 0 ≤ 2 * (m + 1 : ℝ) * q := by positivity
  have h₁ : 0 ≤ (m : ℝ) * d := by positivity
  have hw : d ≤ width X := by
    linarith only [h₀, h₁, hd, splitError_nonneg ν m d S w, ht, hb]
  have he := log_le_log hd hw
  rw [width, log_exp] at he
  exact ⟨_, by linarith only [he], width_inverse hd⟩

theorem split_accuracy (m : ℕ) (X : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε ≤ width X ∧ 2 * (m + 1 : ℝ) * ε ≤ 1 / 8 := by
  have hN : 0 < 2 * (m + 1 : ℝ) := by positivity
  have hw : 0 < width X := exp_pos _
  let r : ℝ := (1 / 8) / (2 * (m + 1 : ℝ))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨min (δ / 2) (min (width X) r), by positivity, ?_, ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  rw [mul_comm]
  exact (le_div_iff₀ hN).mp ((min_le_right _ _).trans (min_le_right _ _))
end Thermal.Stability.Rate
