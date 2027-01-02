/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyMoment

@[expose] public section

/-!
# Finite entropy of the summed marginal
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {ν : Measure Circle} [IsFiniteMeasure ν] {P : (Fin n → Circle) → ℝ}
  {ρ : Circle → ℝ}

theorem coordinate_int {f : Circle → ℝ} (hi : Integrable f ν) (i : Fin n) :
    Integrable (fun x => f (x i)) (configBase ν n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have h := measurePreserving_piFinSuccAbove (α := fun _ => Circle) (fun _ => ν) i
    have hm := hi.comp_fst (configBase ν m)
    exact (h.integrable_comp hm.aestronglyMeasurable).mpr hm

theorem BlockLaw.profile (d : BlockLaw (configBase ν n) P) (hn : 0 < n) (hr : Measurable ρ)
    (h0 : ∀ z, 0 ≤ ρ z) (hm : intensity ν P = law ν ρ) : Profile ν ρ := by
  have hi : Integrable ρ ν := Integrable.of_integral_ne_zero
    ((Poisson.intensity hr h0 d.nn hm d.one).trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have hx : Integrable (fun z => ρ z * log (1 + ρ z)) ν := by
    rw [← integrable_law hr h0, ← hm, intensity, integrable_finsetSum_measure]
    intro i _
    have ht : Measurable (fun z => log (1 + ρ z)) := (measurable_const.add hr).log
    rw [integrable_map_measure ht.aestronglyMeasurable (measurable_pi_apply i).aemeasurable,
      integrable_law d.meas d.nn]
    exact log_test_integrable d.nn d.meas d.ent (fun x => h0 (x i)) (coordinate_int hi i)
  refine ⟨hr, h0, hi, integrable_of_le_of_le (hr.mul hr.log).aestronglyMeasurable
    (ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_) (integrable_const (-1 : ℝ)) hx⟩
  · linarith only [h0 z, self_sub_one_le_mul_log (h0 z)]
  rcases (h0 z).eq_or_lt with hz | hz
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (log_le_log hz (le_add_of_nonneg_left zero_le_one)) hz.le

end Thermal.Stability.Rate
