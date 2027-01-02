/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventEstimate

@[expose] public section

/-!
# The same spill estimate for both intensity errors
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {f g ρ u : Circle → ℝ}

theorem spill_integral {t : ℝ} (ht : 3 / 4 ≤ t) (ht' : t ≤ 5 / 4)
    (hu : Integrable u ν) (hr : Integrable ρ ν) (df : Integrable f ν) (dg : Integrable g ν)
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) :
    let I := Metric.ball (1 : Circle) t
    let B := (∫ z, |u z - ρ z| ∂ν) + (∫ z, |ρ z - (f z + g z)| ∂ν) +
      2 * (chordMoment ν 1 f + chordMoment ν (-1) g)
    (∫ z, |I.indicator u z - f z| ∂ν) ≤ B ∧
      (∫ z, |Iᶜ.indicator u z - g z| ∂ν) ≤ B := by
  have hi : Integrable (fun z => |u z - ρ z|) ν := (hu.sub hr).abs
  have hj : Integrable (fun z => |ρ z - (f z + g z)|) ν := (hr.sub (df.add dg)).abs
  have h₁ := chordMoment_int 1 df
  have h₂ := chordMoment_int (-1) dg
  have hI : MeasurableSet (Metric.ball (1 : Circle) t) := Metric.isOpen_ball.measurableSet
  dsimp only
  unfold chordMoment
  have he := integral_add' (hi.add hj) ((h₁.add h₂).const_mul 2)
  rw [integral_add' hi hj, integral_const_mul, integral_add' h₁ h₂] at he
  rw [← he]
  constructor
  · apply integral_mono (((hu.indicator hI).sub df).abs)
      ((hi.add hj).add ((h₁.add h₂).const_mul 2))
    intro z
    exact (spill_pair ht ht' z (hf z) (hg z) u).1.trans
      (add_le_add (abs_sub_le _ (ρ z) _) le_rfl)
  · apply integral_mono (((hu.indicator hI.compl).sub dg).abs)
      ((hi.add hj).add ((h₁.add h₂).const_mul 2))
    intro z
    exact (spill_pair ht ht' z (hf z) (hg z) u).2.trans
      (add_le_add (abs_sub_le _ (ρ z) _) le_rfl)
end Thermal.Stability.Rate
