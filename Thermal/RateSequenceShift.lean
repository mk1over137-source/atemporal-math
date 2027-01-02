/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountLimit

@[expose] public section

/-!
# A common frame for every central radius
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ A δ : ℝ}

theorem axis_ready_eventually (hν : ν.real Set.univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1)
    {P : ℕ → (Fin (m + 1) → Circle) → ℝ} {ρ : ℕ → Circle → ℝ}
    (d : ∀ j, admissible ν (P j) (ρ j)) (hf : ∀ j, deficit ν γ (P j) (ρ j) ≤ A)
    (hj : Tendsto (fun j => Stability.joint ν γ (P j)) atTop atTop) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∃ Q v, CircleData ν Q v ∧ deficit ν γ Q v = deficit ν γ (P j) (ρ j) ∧
      returnsFits ν (P j) Q ∧ axisReady ν Q v δ := by
  obtain ⟨η, hη, hu⟩ := likely_of_small_moment hν (Nat.succ_pos m) hγ hg A hδ
  filter_upwards [axis_mass_eventually hν hγ hg.le d hf hj (lt_min hδ hη)] with j h
  obtain ⟨Q, v, dv, he, hr, ha, hm⟩ := h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ha
  exact ⟨Q, v, dv, he, hr, h₁, hu dv (he.trans_le (hf j)) h₂ hm⟩

theorem reachesAxis_proved (hν : ν.real Set.univ = 2 * π) (m : ℕ)
    (hγ : 0 < γ) (hg : γ < 1) : reachesAxis ν m γ := by
  intro P ρ d hj hf δ hδ
  obtain ⟨j, Q, v, dv, he, hr, ha⟩ :=
    (axis_ready_eventually hν hγ hg d (fun j => (hf j).le) hj hδ).exists
  exact ⟨j, Q, v, dv, he.le, hr, ha⟩
end Thermal.Stability.Rate
