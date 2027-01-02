/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorIdentity

@[expose] public section

/-!
# The expected number of switches in the retained law
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {f g ρ u : Circle → ℝ} {S : Set Circle}

theorem switch_integral {t : ℝ} (ht : 3 / 4 ≤ t) (ht' : t ≤ 5 / 4)
    (hS : MeasurableSet S) (hu : Integrable u ν) (df : Integrable f ν) (dg : Integrable g ν)
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) :
    let I := Metric.ball (1 : Circle) t
    (∫ z in (S \ I) ∪ (I \ S), u z ∂ν) ≤
      (∫ z, |S.indicator u z - f z| ∂ν) + (∫ z, |Sᶜ.indicator u z - g z| ∂ν) +
      2 * (chordMoment ν 1 f + chordMoment ν (-1) g) := by
  have hl := ((hu.indicator hS).sub df).abs
  have hr := ((hu.indicator hS.compl).sub dg).abs
  have h₁ := chordMoment_int 1 df
  have h₂ := chordMoment_int (-1) dg
  have hI : MeasurableSet (Metric.ball (1 : Circle) t) := Metric.isOpen_ball.measurableSet
  have hA := (hS.diff hI).union (hI.diff hS)
  have he := integral_mono (hu.indicator hA) ((hl.add hr).add ((h₁.add h₂).const_mul 2))
    (fun z => switch_pointwise ht ht' S z (hf z) (hg z) u)
  rw [integral_indicator hA, integral_add' (hl.add hr) ((h₁.add h₂).const_mul 2),
    integral_add' hl hr, integral_const_mul, integral_add' h₁ h₂] at he
  exact he
end Thermal.Stability.Rate
