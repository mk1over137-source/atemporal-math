/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactBound

@[expose] public section

/-!
# Two small deficits give fitted restrictions
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ B ε : ℝ}

theorem fitted_blocks (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (hγ : 0 < γ) (hg : γ < 1) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (P : (Fin (m + 1) → Circle) → ℝ) (p : ℝ),
      0 ≤ p → p < 1 → 2 * (m + 1 : ℝ) * p ≤ B / 2 → singletonBlocks ν γ P p ε →
      ∃ a b : ℂ, diskSplit ν P a b B := by
  have h₀ : 0 < B / 4 := by positivity
  obtain ⟨c, hc, h⟩ := fit_at_accuracy hν Nat.one_pos hγ hg h₀
  obtain ⟨e, he, h'⟩ := fit_at_accuracy hν hm hγ hg h₀
  refine ⟨min c e, lt_min hc he, ?_⟩
  rintro P p hp hq hu ⟨I, u, f, g, hI, hv, du, df, dg, hx⟩
  obtain ⟨a, ha, hf⟩ := h _ _ df
    (by linarith only [(lt_min_iff.mp hx).1, dg.nonneg hν hγ hg hm])
  obtain ⟨b, hb, hg'⟩ := h' _ _ dg
    (by linarith only [(lt_min_iff.mp hx).2, df.nonneg hν hγ hg Nat.one_pos])
  refine ⟨a, b, ha, hb, I, p, u, hI, hv, hp, hq, du, ?_⟩
  simp only [Nat.cast_one, one_mul] at hf
  rw [cutError]
  linarith only [hu, hf, hg']
end Thermal.Stability.Rate
