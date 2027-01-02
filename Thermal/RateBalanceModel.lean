/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceLaw

@[expose] public section

/-!
# An admissible retained law and all its intensity representatives
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {n : ℕ} {γ p : ℝ} {P : (Fin n → Circle) → ℝ}
    {u v ρ : Circle → ℝ} {E : Set (Fin n → Circle)}

variable [IsFiniteMeasure ν]

theorem retained_data (hn : 0 < n) (d : CircleData ν P ρ) (hm : MeasurableSet E)
    (he : (∫ x in E, P x ∂configBase ν n) = p) (hp : 0 ≤ p) (hq : p < 1) :
    ∃ u : Circle → ℝ, CircleData ν (retained p E P) u := by
  rcases hp.eq_or_lt with h | h
  · rw [retained, ite_eq_left h.symm]
    exact ⟨ρ, d⟩
  obtain ⟨f, -, hf, -⟩ := conditional_laws hn d hm he h hq
  rw [retained, ite_eq_right h.ne']
  exact ⟨f, hf⟩

theorem retained_le (hn : 0 < n) (d : CircleData ν P ρ) (hm : MeasurableSet E)
    (he : (∫ x in E, P x ∂configBase ν n) = p) (hp : 0 ≤ p) (hq : p < 1)
    (du : CircleData ν (retained p E P) u) : ∀ᵐ z ∂ν, (1 - p) * u z ≤ ρ z := by
  rcases hp.eq_or_lt with h | h
  · rw [retained, ite_eq_left h.symm] at du
    filter_upwards [same_intensity du d] with z hz
    simp [← h, hz]
  rw [retained, ite_eq_right h.ne'] at du
  exact conditional_le hn d hm he h hq du

end Thermal.Stability.Rate
