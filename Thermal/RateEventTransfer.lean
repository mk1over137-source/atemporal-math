/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventShift

@[expose] public section

/-!
# The two branches of the main event estimate
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem retainedFit.main {ν : Measure Circle} {m : ℕ} {γ c L x H p : ℝ}
    {P : (Fin (m + 1) → Circle) → ℝ} {ρ : Circle → ℝ} {E : Set (Fin (m + 1) → Circle)}
    (h : retainedFit ν γ c L (width x) H p (retained p E P)) (dr : CircleData ν P ρ)
    (hp : 0 ≤ p) : mainFit ν γ c L x H p P ρ E := by
  obtain ⟨a, b, ha, hb, h₁, h₂, -, h⟩ := h
  rcases hp.eq_or_lt with hz | hz
  · rw [retained, ite_eq_left hz.symm] at h
    refine Or.inl ⟨hz.symm, ?_⟩
    simpa only [← hz, add_zero] using (h ρ dr).2
  rw [retained, ite_eq_right hz.ne'] at h
  refine Or.inr ⟨hz, ?_⟩
  intro u du
  exact ⟨(h u du).2, a, b, ha, hb, h₁, h₂, (h u du).1⟩

theorem indicator_split (ν : Measure Circle) (I : Set Circle) (u : Circle → ℝ) :
    ∀ᵐ z ∂ν, u z = I.indicator u z + Iᶜ.indicator u z := by
  apply ae_of_all
  intro z
  by_cases h : z ∈ I <;> simp [h]
end Thermal.Stability.Rate
