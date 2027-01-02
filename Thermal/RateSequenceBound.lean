/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceScalar

@[expose] public section

/-!
# A shared coefficient for the event and energy estimates
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem eventData.raise {ν : Measure Circle} {n : ℕ} {γ c C L x H p : ℝ}
    {Q : (Fin n → Circle) → ℝ} {w : Circle → ℝ} {E : Set (Fin n → Circle)}
    (ev : eventData ν γ c C x H p Q w E)
    (hl : C ≤ L) (hx : 0 ≤ x) (hh : 0 ≤ H) : eventData ν γ c L x H p Q w E := by
  have hw : 0 < width x := exp_pos _
  rcases ev with ⟨hp, hm⟩ | ⟨hp, hm⟩
  · exact Or.inl ⟨hp, hm.trans (add_le_add_right (mul_le_mul_of_nonneg_right hl hw.le) _)⟩
  refine Or.inr ⟨hp, ?_⟩
  intro u hu
  obtain ⟨h₁, σ, d, hd, ha, hb⟩ := hm u hu
  have hs := scale_positive γ hx
  exact ⟨h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_right hl (add_pos hw hp).le) _),
    σ, d, hd, ha.mono fun _ hz => hz.trans hl,
    hb.trans (mul_le_mul_of_nonneg_right hl (by positivity))⟩
end Thermal.Stability.Rate
