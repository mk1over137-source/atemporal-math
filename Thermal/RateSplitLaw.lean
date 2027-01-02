/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitMap

@[expose] public section

/-!
# Pulling a logarithm back through a marginal map

A positive joint density forces positive marginal density almost
everywhere, which justifies adding the two logarithms.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {q : X → ℝ} {f : Y → ℝ} {T : X → Y}

theorem positive_on_law (hf : Measurable f) : ∀ᵐ y ∂law ν f, 0 < f y := by
  rw [law, ae_withDensity_iff hf.ennreal_ofReal]
  exact ae_of_all _ fun y hy => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hy)

theorem positive_on_image (hq : Measurable q) (hf : Measurable f) (ht : Measurable T)
    (he : (law μ q).map T = law ν f) :
    ∀ᵐ x ∂μ, 0 < q x → 0 < f (T x) := by
  have h := positive_on_law (ν := ν) hf
  rw [← he] at h
  have ha := ae_of_ae_map ht.aemeasurable h
  rw [law, ae_withDensity_iff hq.ennreal_ofReal] at ha
  exact ha.mono fun x hx h => hx (ENNReal.ofReal_pos.mpr h).ne'

theorem log_of_image (hq : Measurable q) (hn : ∀ x, 0 ≤ q x)
    (d : BlockLaw ν f) (ht : Measurable T) (he : (law μ q).map T = law ν f) :
    Integrable (fun x => q x * log (f (T x))) μ ∧
      (∫ x, q x * log (f (T x)) ∂μ) = ∫ y, f y * log (f y) ∂ν := by
  have hi := (integrable_law d.meas d.nn).mpr d.ent
  have hm := d.meas.log
  have hr := integral_law ν d.meas d.nn (fun y => log (f y))
  rw [← he] at hi hr
  rw [integral_map ht.aemeasurable hm.aestronglyMeasurable, integral_law μ hq hn] at hr
  exact ⟨(integrable_law hq hn).mp
    ((integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable).mp hi), hr⟩
end Thermal.Stability.Rate
