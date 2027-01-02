/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorTransfer

@[expose] public section

/-!
# Common error budget for comparison data
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- A first count and its two approximate profiles in a common frame. -/
def firstSplit {m : ℕ} (ν : Measure Circle) (P : (Fin (m + 1) → Circle) → ℝ) (d B : ℝ) : Prop :=
  ∃ (S : Set Circle) (q : ℝ) (u : Circle → ℝ), MeasurableSet S ∧
    (∫ x in badCount (m + 1) S, P x ∂configBase ν (m + 1)) = q ∧ 0 ≤ q ∧ q < 1 ∧
    CircleData ν (retained q (badCount (m + 1) S) P) u ∧
    2 * (m + 1 : ℝ) * q + splitError ν m d S u + 4 * (m + 1 : ℝ) * d ≤ B

theorem firstSplit.bounds {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {d B : ℝ}
    {P : (Fin (m + 1) → Circle) → ℝ} {ρ : Circle → ℝ}
    (h : firstSplit ν P d B) (hν : ν.real Set.univ = 2 * π)
    (hd : 0 < d) (hd' : d ≤ 1) (dr : CircleData ν P ρ) :
    poolError ν m d ρ + (m + 1 : ℝ) * d ≤ B ∧
    ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 →
      (∫ x in badCount (m + 1) (Metric.ball (1 : Circle) t), P x ∂configBase ν (m + 1)) ≤ B := by
  obtain ⟨S, q, u, hS, he, hq, hq', du, hb⟩ := h
  obtain ⟨hi, hs⟩ := split_bounds hν hd hd' dr hS he hq hq' du
  constructor
  · linarith only [hi, hb, hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hd.le]
  intro t ht ht'
  linarith only [hs t ht ht', hb, hq, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hq]
end Thermal.Stability.Rate
