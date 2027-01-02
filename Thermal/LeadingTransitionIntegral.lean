/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionDraw

@[expose] public section

/-!
# Disintegration and the exact integral of a marked term
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {a : ℂ} {p : Circle} {g d s B : ℝ}
    {f : (Fin (m + 1) → Circle) → ℝ}

/-- Quantile and remaining labels use a fixed finite measure. -/
abbrev sampleBase (ν : Measure Circle) (m : ℕ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).prod (configBase ν m)

theorem draw_int (ν : Measure Circle) [ν.IsHaarMeasure] (ha : ‖a‖ < 1)
    (hr : Cap.radial a p) (he : 1 - ‖a‖ = d) (hs : s = 1 ∨ s = -1)
    (hg : 0 < g) (hu : g < 1) (hd : 0 < d) (hm : Measurable f) (hf : ∀ z, ‖f z‖ ≤ B) :
    Integrable (draw a p s g d f) (sampleBase ν m) :=
  Integrable.of_bound (draw_meas ha _ _ _ hd hm).aestronglyMeasurable _
    (ae_of_all _ (draw_bound ha hr he hs hg hu hd hf))

private theorem back (y : Fin (m + 1) → Circle) : prepend (y 0) (others 0 y) = y := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rw [prepend, Fin.cons_succ, others_zero]

theorem prepend_integral (ν : Measure Circle) [ν.IsHaarMeasure]
    (f : (Fin (m + 1) → Circle) → ℝ)
    (hi : Integrable (fun q : Circle × (Fin m → Circle) => f (prepend q.1 q.2))
      (ν.prod (configBase ν m))) :
    (∫ z, f z ∂configBase ν (m + 1)) =
      ∫ y, ∫ z, f (prepend z y) ∂ν ∂configBase ν m := by
  have h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 1) => Circle)
    (fun _ => ν) 0
  rw [← integral_prod_symm _ hi, ← h.integral_comp']
  change (∫ z, f z ∂configBase ν (m + 1)) =
    ∫ z, f (prepend (z 0) (others 0 z)) ∂configBase ν (m + 1)
  simp_rw [back]

private theorem marked_int (ν : Measure Circle) [ν.IsHaarMeasure] (ha : ‖a‖ < 1)
    (g : ℝ) (hm : Measurable f) (hf : ∀ z, ‖f z‖ ≤ B) :
    Integrable (fun q : Circle × (Fin m → Circle) =>
      spike a g (prepend q.1 q.2 0) * f (prepend q.1 q.2)) (ν.prod (configBase ν m)) := by
  obtain ⟨C,hC,hc⟩ := spike_bound ha g
  refine Integrable.of_bound (((spike_cont ha g).measurable.comp measurable_fst).mul
    (hm.comp (prepend_meas m))).aestronglyMeasurable (C * B) ?_
  filter_upwards with q
  rw [norm_mul]
  exact mul_le_mul (hc _) (hf _) (norm_nonneg _) hC.le

private theorem marked_circle (hν : ν.real univ = 2 * π) (ha : ‖a‖ < 1)
    (p : Circle) (g : ℝ) (hd : 0 < d) (hm : Measurable f) (hf : ∀ z, ‖f z‖ ≤ B)
    (y : Fin m → Circle) :
    (∫ z, spike a g z * f (prepend z y) ∂ν) / area g d π =
      (∫ u in Icc (0 : ℝ) 1, draw a p 1 g d f (u, y)) +
        ∫ u in Icc (0 : ℝ) 1, draw a p (-1) g d f (u, y) := by
  obtain ⟨C,hC,hc⟩ := spike_bound ha g
  let F := fun z : Circle => spike a g z * f (prepend z y)
  have hF : Integrable F ν := by
    have h₁ : Measurable (fun z => prepend z y) :=
      (prepend_meas m).comp (measurable_id.prodMk measurable_const)
    refine Integrable.of_bound ((spike_cont ha g).measurable.mul
      (hm.comp h₁)).aestronglyMeasurable (C * B) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul (hc _) (hf _) (norm_nonneg _) hC.le
  rw [circle_integral hν p hF, add_div, ← phase_integral g hd (fun t => F (arc p 1 t)),
    ← phase_integral g hd (fun t => F (arc p (-1) t))]
  rfl

theorem draw_integral (hν : ν.real univ = 2 * π) (ha : ‖a‖ < 1)
    (hr : Cap.radial a p) (he : 1 - ‖a‖ = d) (hg : 0 < g) (hu : g < 1)
    (hd : 0 < d) (hm : Measurable f) (hf : ∀ z, ‖f z‖ ≤ B) :
    (∫ z, spike a g (z 0) * f z ∂configBase ν (m + 1)) / area g d π =
      (∫ q, draw a p 1 g d f q ∂sampleBase ν m) +
        ∫ q, draw a p (-1) g d f q ∂sampleBase ν m := by
  have h₁ := draw_int ν ha hr he (Or.inl rfl) hg hu hd hm hf
  have h₂ := draw_int ν ha hr he (Or.inr rfl) hg hu hd hm hf
  rw [prepend_integral ν _ (marked_int ν ha g hm hf), ← integral_div,
    integral_prod_symm _ h₁, integral_prod_symm _ h₂,
    ← integral_add h₁.integral_prod_right h₂.integral_prod_right]
  exact integral_congr_ae (ae_of_all _ (marked_circle hν ha p g hd hm hf))

end Thermal.Stability.Rate.Leading.Transition
