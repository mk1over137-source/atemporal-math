/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceMoment

@[expose] public section

/-!
# A likely interior count for every central cut
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ c δ : ℝ}

theorem likely_of_small_moment (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (A : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ},
      CircleData ν P ρ → deficit ν γ P ρ ≤ A → axisMoment ν ρ < η → axisMassGap ν n ρ →
      ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 → likelyCount ν P (Metric.ball 1 t) δ := by
  let c := min 1 δ / ((n : ℝ) + 1) / 2
  have hc : 0 < c := by unfold c; positivity
  have hb : ((n : ℝ) + 1) * c < min 1 δ := by
    dsimp [c]
    rw [← mul_div_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
    exact half_lt_self (lt_min one_pos hδ)
  obtain ⟨η, hη, hu⟩ := probable_count hν hn hγ hg A hc
  refine ⟨η, hη, ?_⟩
  intro P ρ d hf ha hm t hl hr
  have hI : MeasurableSet (Metric.ball (1 : Circle) t) := measurableSet_ball
  obtain ⟨hs, ht⟩ := hm t hl hr
  obtain ⟨k, hk, hj, hw⟩ := dominant_count hs ht hc.le (sum_count_prob d hI) hb
    (fun k _ => hu d hf ha t hl hr k)
  refine ⟨k, n - k, by omega, hk, by omega, ?_⟩
  have hi : Integrable P (configBase ν n) :=
    Integrable.of_integral_ne_zero (d.h1.trans_ne one_ne_zero)
  have he := (integral_add_compl (measurable_countSet n k hI) hi).trans d.h1
  linarith only [hw, he]
end Thermal.Stability.Rate
