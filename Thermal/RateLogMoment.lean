/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMixtureLaw

@[expose] public section

/-!
# Integrability of the logarithmic chord

Use the pointwise estimate from Thermal.StabCompactKernel with the
inverse square-root chord already used for affinity. A varying pole in
the second variable needs no bound on its density.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  (ν : Measure Circle) [ν.IsHaarMeasure]

theorem chord_log_bound (z w : Circle) :
    ‖log (dist z w)‖ ≤ 2 + 2 * halfChord w z := by
  rcases dist_nonneg (x := z) (y := w) |>.eq_or_lt with h | h
  · simp only [← h, log_zero, norm_zero]
    exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (halfChord_nonneg _ _))
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [halfChord, rpow_def_of_pos h]
    linarith only [add_one_le_exp (log (dist z w) * (-(1 / 2)))]
  · have hd : dist z w ≤ 2 := by
      change dist (z : ℂ) (w : ℂ) ≤ _
      rw [dist_eq_norm]
      simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (z : ℂ) (w : ℂ)
    linarith only [hd, log_le_self h.le, halfChord_nonneg w z]

theorem log_dist_int (z : Circle) : Integrable (fun w => log (dist z w)) ν := by
  have hb := (integrable_const (μ := ν) (2 : ℝ)).add ((halfChord_int ν z).const_mul 2)
  refine hb.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w => ?_)
  rw [dist_comm z w]
  exact chord_log_bound w z

theorem halfChord_mass (w : Circle) :
    (∫ z, ‖halfChord w z‖ ∂ν) = ∫ z, halfChord 1 z ∂ν := by
  simp_rw [Real.norm_of_nonneg (halfChord_nonneg w _)]
  simpa only [halfChord, dist_comm w, dist_comm (1 : Circle)] using Poisson.integral_singular ν w

theorem moving_log_int [IsFiniteMeasure μ] {f : X → Circle} (hf : Measurable f) :
    Integrable (fun p : Circle × X => log (dist p.1 (f p.2))) (ν.prod μ) := by
  have hi : Integrable (fun p : Circle × X => halfChord (f p.2) p.1) (ν.prod μ) := by
    apply (integrable_prod_iff' (Measurable.aestronglyMeasurable (by unfold halfChord; fun_prop))).mpr
    refine ⟨ae_of_all _ fun y => halfChord_int ν (f y), ?_⟩
    simp_rw [halfChord_mass]
    exact integrable_const _
  exact ((integrable_const (μ := ν.prod μ) (2 : ℝ)).add (hi.const_mul 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun p => chord_log_bound p.1 (f p.2))

end Thermal.Stability.Rate
