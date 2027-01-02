/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSecondOrder

@[expose] public section

/-!
# Bound the cost of a wrong count by the conditional entropy

The common cut determines both the conditional and the exceptional
integral. The tilt uses the full intensity, without replacing it by the fit.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {γ : ℝ}

theorem conditional_cap (hν : ν.real Set.univ = 2 * π) (m : ℕ)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 →
      let E := badCount (m + 1) (Metric.ball (1 : Circle) t)
      ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ), CircleData ν P ρ →
      ∀ p : ℝ, (∫ y in E, P y ∂Measure.pi (fun _ => ν)) = p → 0 < p → p < 1 →
      ∀ u : Circle → ℝ, CircleData ν (fun y => (1 - p)⁻¹ * Eᶜ.indicator P y) u →
      ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 →
      ‖pole (-south (width x)) a‖ ≤ 1 / 2 → ‖pole (south (width x)) b‖ ≤ 1 / 2 →
      ∀ H : ℝ, 0 ≤ H → relative ν u (pool m a b) ≤ ((m + 1 : ℕ) : ℝ) * H →
      (∫ y in E, weight ν γ (pool m a b) ρ y ∂Measure.pi (fun _ => ν)) ≤
        C * (scale γ x + width x ^ γ * (H + p) ^ (1 - γ)) := by
  obtain ⟨C, hC, hc⟩ := exceptional_cap hν m hγ hg (exp_pos 2).le
  refine ⟨C * (1 + ((m + 1 : ℕ) : ℝ) ^ (1 - γ)), by positivity, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (0 : ℝ)] with x hx hx'
  intro t ht ht' E P ρ d p he hp hq u du a b ha hb h₁ h₂ H hH hr
  have hm : MeasurableSet E := measurable_badCount _ Metric.isOpen_ball.measurableSet
  obtain ⟨e, h, hi, hint, hdom⟩ := conditional_excess hν d hm he hp hq du ha hb
  refine le_trans (hx t ht ht' a b ha hb h₁ h₂ ρ d.h0 d.hρ
    (d.density_integrable (Nat.succ_pos _)) d.mass_eq e _ h hi ?_ hdom)
    (enlarge_mass hC.le (Nat.cast_nonneg _) hx' hH hp.le)
  rw [hint, mul_add]
  exact add_le_add_left hr _

end Thermal.Stability.Rate
