/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateLogMoment

@[expose] public section

/-!
# Pair energy of continuous densities

Split off either coordinate to test one summand. Boundedness of a
continuous density on the compact configuration space suffices.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}

theorem coordinate_log_int (ν : Measure Circle) [ν.IsHaarMeasure] (i j : Fin (m + 1))
    (hne : i ≠ j) :
    Integrable (fun y => log (dist (y i) (y j))) (Measure.pi fun _ => ν) := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne.symm
  have h := measurePreserving_piFinSuccAbove (α := fun _ => Circle) (fun _ => ν) i
  have ht := moving_log_int ν (μ := Measure.pi fun _ : Fin m => ν) (measurable_pi_apply k)
  exact (h.integrable_comp ht.aestronglyMeasurable).mpr ht

theorem pairSum_int (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ) :
    Integrable pairSum (Measure.pi fun _ : Fin (m + 1) => ν) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
    (coordinate_log_int ν i j (Finset.mem_Ioi.mp hj).ne).neg

theorem compact_mul_int {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Continuous f) (hi : Integrable g μ) : Integrable (fun y => f y * g y) μ := by
  obtain ⟨C, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact hi.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun y => hc y (Set.mem_univ _))

theorem continuous_data {P : (Fin (m + 1) → Circle) → ℝ} {ρ : Circle → ℝ}
    (hc : Continuous P) (hp : ∀ y, 0 ≤ P y)
    (hone : (∫ y, P y ∂Measure.pi (fun _ => ν)) = 1) (d : Profile ν ρ)
    (hm : intensity ν P = law ν ρ) : CircleData ν P ρ :=
  ⟨d.meas, d.nn, hc.measurable, hp, hm, hone, ent_integrable hc,
    compact_mul_int hc (pairSum_int ν m), d.ent⟩

variable {a b : ℂ} {γ : ℝ} (hν : ν.real Set.univ = 2 * π)

include hν

theorem joint_data (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    CircleData ν (joint i a hb γ) (pool m a b) :=
  continuous_data (joint_continuous i ha hb hγ) (joint_nonneg i ha hb γ)
    (joint_mass ν hν i ha hb hγ)
    (profile_continuous ν (pool_continuous m ha hb) (fun z => (pool_pos m ha hb z).le))
    (joint_intensity hν i ha hb hγ)

theorem joint_average_data (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    CircleData ν (mixture (fun i : Fin (m + 1) => joint i a hb γ)) (pool m a b) :=
  mixture_data (Nat.succ_pos m) (fun i => joint_continuous i ha hb hγ)
    (fun i => joint_data hν i ha hb hγ)

end Thermal.Stability.Rate
