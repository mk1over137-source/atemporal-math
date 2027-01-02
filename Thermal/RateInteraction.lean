/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMarginal

@[expose] public section

/-!
# Integrability at every pair of distinct labels
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure] {P : (Fin n → Circle) → ℝ}

theorem coordinate_half_int (ν : Measure Circle) [ν.IsHaarMeasure] (i j : Fin n) (hij : i ≠ j) :
    Integrable (fun x => halfChord (x j) (x i)) (configBase ν n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have h := measurePreserving_piFinSuccAbove (α := fun _ => Circle) (fun _ => ν) i
    have hi : Integrable (fun p : Circle × (Fin m → Circle) => halfChord (p.2 k) p.1)
        (ν.prod (configBase ν m)) := by
      apply (integrable_prod_iff' (Measurable.aestronglyMeasurable
        (by unfold halfChord; fun_prop))).mpr
      refine ⟨ae_of_all _ fun y => halfChord_int ν (y k), ?_⟩
      simp_rw [halfChord_mass]
      exact integrable_const _
    exact (h.integrable_comp hi.aestronglyMeasurable).mpr hi

theorem BlockLaw.log_pair (d : BlockLaw (configBase ν n) P) (i j : Fin n) (hij : i ≠ j) :
    Integrable (fun x => P x * (-log (dist (x i) (x j)))) (configBase ν n) := by
  have ht := log_test_integrable d.nn d.meas d.ent (fun x => halfChord_nonneg (x j) (x i))
    (coordinate_half_int ν i j hij)
  apply distance_test_integrable d.nn d.integrable (by fun_prop) (fun x => dist_nonneg) _ ht
  intro x
  change dist (x i : ℂ) (x j : ℂ) ≤ _
  rw [dist_eq_norm]
  simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (x i : ℂ) (x j : ℂ)

theorem BlockLaw.interaction (d : BlockLaw (configBase ν n) P) :
    Integrable (fun x => P x * pairSum x) (configBase ν n) := by
  simp_rw [pairSum, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
    d.log_pair i j (Finset.mem_Ioi.mp hj).ne

end Thermal.Stability.Rate
