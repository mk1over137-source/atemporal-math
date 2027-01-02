/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyMass

@[expose] public section

/-!
# Bounded joint entropy for spread laws
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ}
  {n : ℕ} {P : (Fin n → Circle) → ℝ} {c r R γ : ℝ}

theorem spread_cap (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ ≤ 1) (hR : 0 < R) (A : ℝ) :
    ∃ K : ℝ, ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ ≤ A → (∀ x, localMass ν ρ R x ≤ 1 / 16) →
      Stability.joint ν γ P ≤ K := by
  obtain ⟨T, ht⟩ := spread_energy hν hn hR
  obtain ⟨C, -, h⟩ := law_budget ν hn hγ hg A
  refine ⟨2 * T + 3 * C, ?_⟩
  intro P ρ d hf hρ
  obtain ⟨hm, hj⟩ := h P ρ d
  have he := ht P ρ d hρ
  unfold pairing at he
  linarith only [hm, hj hf, he]
end Thermal.Stability.Rate
