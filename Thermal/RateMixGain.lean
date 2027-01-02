/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePoolGain

@[expose] public section

/-!
# Expectation of a one-coordinate gain

Projection to the distinguished coordinate keeps its entire Poisson law.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {a b : ℂ} {γ d : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]
  (hν : ν.real Set.univ = 2 * π)

theorem gain_integrable (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    Integrable (fun x => joint i a hb γ x * poolGain m a b (x i)) (Measure.pi fun _ => ν) :=
  ((joint_continuous i ha hb hγ).mul ((poolGain_continuous m ha hb).comp
    (continuous_apply i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hν

theorem joint_first_expectation (i : Fin (m + 1))
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) {f : Circle → ℝ} (hf : Measurable f) :
    (∫ x, joint i a hb γ x * f (x i) ∂Measure.pi (fun _ => ν)) =
      ∫ z, poissonP a z * f z ∂ν := by
  have h := joint_first ν hν i ha hb hγ
  unfold coord at h
  calc
    _ = ∫ x, f (x i) ∂law (Measure.pi fun _ => ν) (joint i a hb γ) :=
      (integral_law _ (joint_continuous i ha hb hγ).measurable
        (joint_nonneg i ha hb γ) (fun x => f (x i))).symm
    _ = _ := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable, h,
        integral_law ν (poissonP_continuous ha).measurable (fun z => (poissonP_pos ha z).le)]
      rfl

theorem joint_gain (hm : 1 ≤ m) (i : Fin (m + 1)) (hγ : 0 ≤ γ)
    (hd : 0 < d) (hg : d ≤ 1) (hb : ‖south d‖ < 1) :
    d / 8 ≤ ∫ x, joint i (-south d) hb γ x * poolGain m (-south d) (south d) (x i)
      ∂Measure.pi (fun _ => ν) := by
  have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
  rw [joint_first_expectation hν i ha hb hγ (poolGain_continuous m ha hb).measurable]
  exact poolGain_average hν hm hd hg

end Thermal.Stability.Rate
