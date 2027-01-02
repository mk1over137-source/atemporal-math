/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactModel

@[expose] public section

/-!
# A reliable cut gives a fitted cut
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ B ε : ℝ}

theorem diskSplit_of_reliable (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (hγ : 0 < γ) (hg : γ < 1) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ ≤ threshold (m + 1) γ → reliableCut ν P η →
      ∃ a b : ℂ, diskSplit ν P a b B := by
  obtain ⟨ε, hε, h⟩ := fitted_blocks hν hm hγ hg hB
  have hm' := splitModulus_pos hg (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity)
  have hp : 0 < B / 2 / (2 * (m + 1 : ℝ)) := by positivity
  obtain ⟨η, hη, h'⟩ := reliable_blocks hν hγ hg (lt_min hε hm') (min_le_right _ _) hp
  refine ⟨η, hη, ?_⟩
  intro P ρ d hf hr
  obtain ⟨p, h₀, h₁, ht, I, u, f, g, hI, he, du, df, dg, hv⟩ := h' P ρ d hf hr
  have hu := (lt_div_iff₀ (by positivity)).mp ht
  rw [mul_comm] at hu
  exact h P p h₀ h₁ hu.le ⟨I, u, f, g, hI, he, du, df, dg, (lt_min_iff.mp hv).1⟩
end Thermal.Stability.Rate
