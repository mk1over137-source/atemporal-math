/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateRight

@[expose] public section

/-!
# The original exponential test
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}

theorem half_product_iff (hν : ν.real Set.univ = 2 * π) (hn : 2 ≤ n)
    (hγ : 0 < γ) (hg : γ < 1) :
    (∃ B : ℝ, 0 < B ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      admissible ν P ρ → deficit ν γ P ρ < threshold n γ →
      (threshold n γ - deficit ν γ P ρ) * exp (Stability.joint ν γ P / 2) ≤ B) ↔
      1 / 2 < γ := by
  refine ⟨?_, fun h => half_product_bound hν hn h hg⟩
  rintro ⟨B, -, hb⟩
  by_contra! h
  obtain ⟨P, ρ, d, hf, -, hl⟩ := half_product_large hν hn hγ h B 0
  exact hl.not_ge (hb P ρ d hf)
end Thermal.Stability.Rate
