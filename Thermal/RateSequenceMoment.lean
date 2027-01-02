/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceModel

@[expose] public section

/-!
# A count of appreciable probability is near the expected count
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ c δ : ℝ}

theorem probable_count (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (A : ℝ) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ},
      CircleData ν P ρ → deficit ν γ P ρ ≤ A → axisMoment ν ρ < η →
      ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 → ∀ k : ℕ,
      c ≤ (∫ x in countSet n k (Metric.ball 1 t), P x ∂configBase ν n) →
      |(k : ℝ) - localMass ν ρ t 1| < 1 / 32 := by
  obtain ⟨η, hη, hu⟩ := event_cut_mass hν hn hγ hg A hc
  refine ⟨η, hη, ?_⟩
  intro P ρ d hf ha t hl hr k hp
  let E := countSet n k (Metric.ball 1 t)
  let p := ∫ x in E, P x ∂configBase ν n
  have he : MeasurableSet E := measurable_countSet _ _ measurableSet_ball
  rcases lt_or_ge p 1 with hs | hs
  · obtain ⟨v, dv, hv⟩ := hu d hf ha he (rfl : (∫ x in E, P x ∂configBase ν n) = p) hp hs
    have hw : localMass ν v t 1 = k := by
      apply mass_of_count hn dv
      refine ae_of_all _ fun x hx => ?_
      by_contra hn'
      exact hx (by rw [Set.indicator_of_notMem (show x ∉ E from hn'), mul_zero])
    rw [← hw]
    exact hv t hl hr
  have hi : Integrable P (configBase ν n) :=
    Integrable.of_integral_ne_zero (d.h1.trans_ne one_ne_zero)
  have hx : p + (∫ x in Eᶜ, P x ∂configBase ν n) = 1 := (integral_add_compl he hi).trans d.h1
  have hz : (∫ x in Eᶜ, P x ∂configBase ν n) = 0 :=
    le_antisymm (by linarith only [hx, hs]) (integral_nonneg d.hp)
  have ht := null_support d he.compl hz
  rw [compl_compl] at ht
  have hw : localMass ν ρ t 1 = k := mass_of_count hn d t ht
  rw [hw, sub_self, abs_zero]
  norm_num
end Thermal.Stability.Rate
