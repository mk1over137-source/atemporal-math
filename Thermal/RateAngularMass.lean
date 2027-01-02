/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularTransfer

@[expose] public section

/-!
# Uniform bounds on cut mass
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} {ρ v : Circle → ℝ} {x : Circle}
  {α R : ℝ} {T : Circle → Circle}

/-- Control of every central cut in the image by the same two source masses. -/
theorem mapsCaps.mass (h : mapsCaps x α R T) (hb : α ≤ 1 / 8)
    (hm : Measurable T) (hi : Integrable ρ ν) (hn : ∀ z, 0 ≤ ρ z)
    (he : ∀ f : Circle → ℝ, Measurable f →
      (∫ z, v z * f z ∂ν) = ∫ z, ρ z * f (T z) ∂ν)
    {t : ℝ} (hl : 3 / 4 ≤ t) (hu : t ≤ 5 / 4) :
    (∫ z, ρ z ∂ν) - localMass ν ρ R x ≤ localMass ν v t 1 ∧
    localMass ν v t 1 ≤ (∫ z, ρ z ∂ν) - localMass ν ρ (α ^ 2 * R) x := by
  have hf : Measurable (fun z : Circle => if dist 1 z < t then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
      measurable_const
  have eq := he _ hf
  simp only [mul_ite, mul_one, mul_zero] at eq
  have hk : Integrable (fun z => if dist 1 (T z) < t then ρ z else 0) ν :=
    hi.indicator (s := {z | dist 1 (T z) < t})
      (measurableSet_lt (measurable_const.dist hm) measurable_const)
  have heq : localMass ν v t 1 = ∫ z, if dist 1 (T z) < t then ρ z else 0 ∂ν := eq
  rw [heq]
  unfold localMass
  rw [← integral_sub hi (local_integrable hi R x),
    ← integral_sub hi (local_integrable hi (α ^ 2 * R) x)]
  constructor
  · refine integral_mono (hi.sub (local_integrable hi R x)) hk ?_
    intro z
    dsimp only
    by_cases hz : dist x z < R
    · rw [ite_eq_left hz, sub_self]
      split
      · exact hn z
      · exact le_rfl
    · rw [ite_eq_right hz, ite_eq_left ((h.at_cut hb hl hu z).2 (le_of_not_gt hz)), sub_zero]
  · refine integral_mono hk (hi.sub (local_integrable hi (α ^ 2 * R) x)) ?_
    intro z
    dsimp only
    by_cases hz : dist x z < α ^ 2 * R
    · rw [ite_eq_left hz, ite_eq_right ((h.at_cut hb hl hu z).1 hz), sub_self]
    · rw [ite_eq_right hz, sub_zero]
      split
      · exact le_rfl
      · exact hn z
end Thermal.Stability.Rate
