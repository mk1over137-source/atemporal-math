/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCutBound

@[expose] public section

/-!
# The measure on radii and the separated interaction

An ordered pair contributes on an interval open at the smaller
radius and closed at the larger radius.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

/-- Lebesgue measure on the interval of admissible radii. -/
abbrev cutBase : Measure ℝ := volume.restrict (Icc (3 / 4 : ℝ) (5 / 4))

theorem cutBase_mass : cutBase.real univ = 1 / 2 := by
  rw [cutBase, measureReal_restrict_apply_univ, volume_real_Icc]
  norm_num

/-- The shifted kernel counted only for an inside point and an outside point. -/
def crossAt (t : ℝ) (z : Circle × Circle) : ℝ :=
  (Ioc (dist z.1 1) (dist z.2 1)).indicator (fun _ => crossLog z.1 z.2) t

theorem crossAt_nonneg (t : ℝ) (z : Circle × Circle) : 0 ≤ crossAt t z :=
  indicator_nonneg (fun _ _ => crossLog_nonneg _ _) _

theorem crossAt_measurable :
    Measurable (fun z : (Circle × Circle) × ℝ => crossAt z.2 z.1) := by
  have hm : MeasurableSet {z : (Circle × Circle) × ℝ |
      dist z.1.1 1 < z.2 ∧ z.2 ≤ dist z.1.2 1} :=
    (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
  have hk : Measurable (fun z : (Circle × Circle) × ℝ => crossLog z.1.1 z.1.2) := by
    unfold crossLog
    fun_prop
  exact hk.indicator hm

theorem crossAt_integrable (z : Circle × Circle) :
    Integrable (fun t => crossAt t z) cutBase :=
  (integrable_const _).indicator measurableSet_Ioc
end Thermal.Stability.Rate
