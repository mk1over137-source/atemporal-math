/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionSample
public import Thermal.LeadingCapTwo

@[expose] public section

/-!
# Single-coordinate weights for the singular density
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {a : ℂ} {I : Set Circle} {g c : ℝ} {n m : ℕ}

/-- The density of an individual mark before division by the sum. -/
def spike (a : ℂ) (g : ℝ) (z : Circle) := (den a z ^ (2 * g))⁻¹

/-- Sum over all candidate marks. -/
def spikes (n : ℕ) (a : ℂ) (g : ℝ) (z : Fin n → Circle) := ∑ i, spike a g (z i)

/-- Remove the whole singularity, without breaking ties between points. -/
def smooth (n : ℕ) (a : ℂ) (I : Set Circle) (c g : ℝ) (z : Fin n → Circle) :=
  singular n a I c g z / spikes n a g z

theorem spike_pos (ha : ‖a‖ < 1) (g : ℝ) (z : Circle) : 0 < spike a g z :=
  inv_pos.mpr (rpow_pos_of_pos (den_pos ha z) _)

theorem spike_cont (ha : ‖a‖ < 1) (g : ℝ) : Continuous (spike a g) :=
  ((den_continuous a).rpow_const fun z => Or.inl (den_pos ha z).ne').inv₀
    fun z => (rpow_pos_of_pos (den_pos ha z) _).ne'

theorem spikes_pos (ha : ‖a‖ < 1) (g : ℝ) (z : Fin (m + 1) → Circle) : 0 < spikes (m + 1) a g z :=
  Finset.sum_pos (fun i _ => spike_pos ha g (z i)) Finset.univ_nonempty

theorem smooth_meas (n : ℕ) (ha : ‖a‖ < 1) (hI : MeasurableSet I) (hc : 0 ≤ c)
    (hg : 0 ≤ g) : Measurable (smooth n a I c g) :=
  (singular_measurable n ha hI hc hg).div (Finset.measurable_fun_sum _
    fun i _ => (spike_cont ha g).measurable.comp (measurable_pi_apply i))

theorem smooth_nonneg (ha : ‖a‖ < 1) (I : Set Circle) (hc : 0 ≤ c) (g : ℝ)
    (z : Fin (m + 1) → Circle) : 0 ≤ smooth (m + 1) a I c g z :=
  div_nonneg (singular_nonneg _ ha _ hc _ _) (spikes_pos ha g z).le

theorem split_singular (ha : ‖a‖ < 1) (I : Set Circle) (c g : ℝ)
    (z : Fin (m + 1) → Circle) :
    singular (m + 1) a I c g z = ∑ i, spike a g (z i) * smooth (m + 1) a I c g z := by
  rw [← Finset.sum_mul, smooth]
  exact (mul_div_cancel₀ _ (spikes_pos ha g z).ne').symm

theorem smooth_perm (a : ℂ) (I : Set Circle) (c g : ℝ) (z : Fin n → Circle)
    (σ : Equiv.Perm (Fin n)) : smooth n a I c g (z ∘ σ) = smooth n a I c g z := by
  have hs : z ∘ σ ∈ allowed n a I ↔ z ∈ allowed n a I :=
    (σ.surjective.forall (p := fun i => move a (z i) ∈ I)).symm
  have hd : spikes n a g (z ∘ σ) = spikes n a g z :=
    Equiv.sum_comp σ (fun j => spike a g (z j))
  have hf : (∏ j, factor a c g ((z ∘ σ) j)) = ∏ j, factor a c g (z j) :=
    Equiv.prod_comp σ (fun j => factor a c g (z j))
  have he : Sharp.P n g (z ∘ σ) = Sharp.P n g z := by
    rw [Sharp.P, Sharp.P, Angle.chordProduct_perm]
  rw [smooth, hd, smooth]
  unfold singular
  by_cases hz : z ∈ allowed n a I
  · rw [Set.indicator_of_mem (hs.mpr hz), Set.indicator_of_mem hz, hf, he]
  rw [Set.indicator_of_notMem (mt hs.mp hz), Set.indicator_of_notMem hz]

theorem smooth_le (ha : ‖a‖ < 1) (I : Set Circle) (hc : 0 ≤ c) (g : ℝ)
    (z : Fin (m + 1) → Circle) :
    smooth (m + 1) a I c g z ≤ den a (z 0) ^ (2 * g) * singular (m + 1) a I c g z := by
  have h : spike a g (z 0) ≤ spikes (m + 1) a g z :=
    Finset.single_le_sum (f := fun i => spike a g (z i))
      (fun _ _ => (spike_pos ha _ _).le) (Finset.mem_univ 0)
  apply (div_le_div_of_nonneg_left (singular_nonneg _ ha I hc g z) (spike_pos ha _ _) h).trans
  rw [spike, div_inv_eq_mul, mul_comm]

end Thermal.Stability.Rate.Leading.Transition
