/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateWidth

@[expose] public section

/-!
# An upper bound for the exceptional Gibbs integral

Both one-coordinate tests hold at the same radius. The estimate is
uniform in the choice of cut, displaced poles, profile and error mass.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {γ A : ℝ}

theorem exceptional_cap (hν : ν.real Set.univ = 2 * π) (m : ℕ)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 →
      ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 →
      ‖pole (-south (width x)) a‖ ≤ 1 / 2 → ‖pole (south (width x)) b‖ ≤ 1 / 2 →
      ∀ s : Circle → ℝ, (∀ z, 0 ≤ s z) → Measurable s → Integrable s ν →
      (∫ z, s z ∂ν) = ((m + 1 : ℕ) : ℝ) →
      ∀ (e : Circle → ℝ) (w : ℝ), (∀ z, 0 ≤ e z) → Integrable e ν → (∫ z, e z ∂ν) ≤ w →
      (∀ᵐ z ∂ν, s z ≤ A * pool m a b z + e z) →
      (∫ x' in badCount (m + 1) (Metric.ball (1 : Circle) t),
        weight ν γ (pool m a b) s x' ∂Measure.pi fun _ => ν) ≤
          C * (scale γ x + width x ^ γ * w ^ (1 - γ)) := by
  obtain ⟨M, hM, hm⟩ := eventual_poles hν hγ hg
  obtain ⟨C, hC, hc⟩ := occupation_bound hν m hγ hg
  have hk := comparisonCost_pos m hA
  refine ⟨_, mul_pos hC (wrongCost_pos γ hk hM.le), ?_⟩
  filter_upwards [hm] with x hx
  obtain ⟨hl, hv, h₃, h₄⟩ := hx
  intro t ht ht' a b ha hb h₁ h₂ s hs hsm hsi hmass e w he hei hew hdom
  have hw : 0 ≤ w := (integral_nonneg he).trans hew
  have hd : 0 < width x := exp_pos _
  have hu := south_interior hd (by linarith)
  have hn : ‖-south (width x)‖ < 1 := by rwa [norm_neg]
  have hI : MeasurableSet (Metric.ball (1 : Circle) t) := Metric.isOpen_ball.measurableSet
  rw [mul_assoc C]
  refine hc a b ha hb s hsm hs hsi hmass _ hI _ ?_ ?_
  · exact restricted_comparison hν hγ hg hk.le hd hw ha hu hs hsm hsi he hei hew hdom
      hM.le hv h₃ hI.compl fun _ hz => outside_comparison m hA hd hl ha hb h₁ h₂ ht hz
  exact restricted_comparison hν hγ hg hk.le hd hw hb hn hs hsm hsi he hei hew hdom
    hM.le hv h₄ hI fun _ hz => inside_comparison m hA hd hl ha hb h₁ h₂ ht' hz

end Thermal.Stability.Rate
