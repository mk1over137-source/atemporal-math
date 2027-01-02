/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGroupBound

@[expose] public section

/-!
# Two nearby fits with common constants

Use the measured group intensities themselves as the witnesses to the decomposition.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {γ : ℝ} {m : ℕ}

theorem fit_groups (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : (Fin 1 → Circle) → ℝ) (Q : (Fin m → Circle) → ℝ)
      (u v w : Circle → ℝ) (α β : ℂ),
      CircleData ν P v → CircleData ν Q w → (∀ᵐ z ∂ν, u z = v z + w z) →
      ‖α‖ < 1 → ‖β‖ < 1 →
      (∫ z, |v z - poissonP α z| ∂ν) ≤ 1 / 4 →
      (∫ z, |w z - m * poissonP β z| ∂ν) ≤ 1 / 4 →
      deficit ν γ P v + deficit ν γ Q w < c / 64 →
      ∃ (H : ℝ) (a b : ℂ), 0 ≤ H ∧ H ≤ 1 / 64 ∧ ‖a‖ < 1 ∧ ‖b‖ < 1 ∧
        ‖pole α a‖ ≤ 1 / 2 ∧ ‖pole β b‖ ≤ 1 / 2 ∧ pairFit ν m u a b H ∧
        c * H ≤ deficit ν γ P v + deficit ν γ Q w := by
  obtain ⟨c₁, h₁, f⟩ := near_fit hν Nat.one_pos hγ hg
  obtain ⟨c₂, h₂, g⟩ := near_fit hν hm hγ hg
  refine ⟨min c₁ c₂, lt_min h₁ h₂, ?_⟩
  intro P Q u v w α β d e hu hα hβ hv hw h
  have hp := d.nonneg hν hγ hg Nat.one_pos
  have hq := e.nonneg hν hγ hg hm
  have hv' : deficit ν γ P v < c₁ / 64 := by
    linarith only [h, hq, min_le_left c₁ c₂]
  have hw' : deficit ν γ Q w < c₂ / 64 := by
    linarith only [h, hp, min_le_right c₁ c₂]
  obtain ⟨a, ha, ha', p, r⟩ := f P v α d hα (by simpa using hv) hv'
  obtain ⟨b, hb, hb', q, s⟩ := g Q w β e hβ hw hw'
  simp only [Nat.cast_one, one_mul] at p r
  obtain ⟨hl, he⟩ := combine_fit h₁ h₂ h p q r s
  refine ⟨_, a, b, add_nonneg p q, hl, ha, hb, ha', hb', ?_, he⟩
  exact ⟨v, w, profile_of_law Nat.one_pos d, profile_of_law hm e, by simpa using d.mass_eq,
    e.mass_eq, hu, le_rfl⟩

end Thermal.Stability.Rate
