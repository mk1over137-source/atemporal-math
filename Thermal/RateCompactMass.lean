/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactControl

@[expose] public section

/-!
# Axial count concentration
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Some count strictly between zero and n fails with probability below δ. -/
def likelyCount {n : ℕ} (ν : Measure Circle) (P : (Fin n → Circle) → ℝ)
    (I : Set Circle) (δ : ℝ) : Prop :=
  ∃ k l : ℕ, n = k + l ∧ 0 < k ∧ 0 < l ∧
    (∫ x in (countSet n k I)ᶜ, P x ∂configBase ν n) < δ

/-- The count may depend on the radius. The marginal moment refers to
the original intensity in this frame, before retaining any event. -/
def axisReady {n : ℕ} (ν : Measure Circle) (P : (Fin n → Circle) → ℝ)
    (ρ : Circle → ℝ) (δ : ℝ) : Prop :=
  axisMoment ν ρ < δ ∧ ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 →
    likelyCount ν P (Metric.ball 1 t) δ
end Thermal.Stability.Rate
