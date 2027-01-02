/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitEstimate

@[expose] public section

/-!
# Locking a small-deficit fit to a nominal interior parameter
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {γ : ℝ} {n : ℕ}

theorem near_fit (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) (hγ : 0 < γ) (hg : γ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : (Fin n → Circle) → ℝ) (u : Circle → ℝ) (α : ℂ),
      CircleData ν P u → ‖α‖ < 1 →
      (∫ z, |u z - n * poissonP α z| ∂ν) ≤ 1 / 4 → deficit ν γ P u < c / 64 →
      ∃ a : ℂ, ‖a‖ < 1 ∧ ‖pole α a‖ ≤ 1 / 2 ∧
        0 ≤ relative ν u (fun z => n * poissonP a z) ∧
        c * relative ν u (fun z => n * poissonP a z) ≤ deficit ν γ P u := by
  obtain ⟨c, hc, h⟩ := group_fit hν hn hγ hg
  refine ⟨c, hc, ?_⟩
  intro P u α d hα hx hf
  obtain ⟨a, ha, hr, he, hy⟩ := h P u d (by linarith only [hc, hf])
  refine ⟨a, ha, fit_half hν hn hα ha (profile_of_law hn d).mass hx hy ?_, hr, he⟩
  apply le_of_mul_le_mul_left _ hc
  linarith only [hf, he]

end Thermal.Stability.Rate
