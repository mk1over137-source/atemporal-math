/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitScalar

@[expose] public section

/-!
# Finite entropy of the projected densities

The integrability hypotheses for the sections hold almost everywhere.
The first block proof applies to the second after swapping the factors.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {q : X × Y → ℝ}

theorem BlockLaw.swap [SFinite μ] [SFinite ν] (d : BlockLaw (μ.prod ν) q) :
    BlockLaw (ν.prod μ) (q ∘ Prod.swap) :=
  ⟨d.meas.comp measurable_swap, fun _ => d.nn _, (integral_prod_swap q).trans d.one, d.ent.swap⟩

theorem BlockLaw.first [IsFiniteMeasure μ] [IsFiniteMeasure ν] (d : BlockLaw (μ.prod ν) q) :
    BlockLaw μ (firstBlock ν q) := by
  have hm := firstBlock_measurable (ν := ν) d.meas
  have hn : ∀ x, 0 ≤ firstBlock ν q x := fun _ => integral_nonneg fun _ => d.nn _
  refine ⟨hm, hn, (integral_prod _ d.integrable).symm.trans d.one, ?_⟩
  have hi := d.integrable.integral_prod_left
  have he := d.ent.integral_prod_left
  refine integrable_of_le_of_le (hm.mul hm.log).aestronglyMeasurable ?_ ?_
    (integrable_const (-1 : ℝ)) (he.add (hi.const_mul (ν.real Set.univ - 1)))
  · exact ae_of_all _ fun x => (by linarith only [hn x] :
      -1 ≤ firstBlock ν q x - 1).trans (self_sub_one_le_mul_log (hn x))
  filter_upwards [d.integrable.prod_right_ae, d.ent.prod_right_ae] with x hx hy
  exact section_entropy (fun y => d.nn (x, y)) hx hy

theorem BlockLaw.second [IsFiniteMeasure μ] [IsFiniteMeasure ν] (d : BlockLaw (μ.prod ν) q) :
    BlockLaw ν (secondBlock μ q) :=
  d.swap.first
end Thermal.Stability.Rate
