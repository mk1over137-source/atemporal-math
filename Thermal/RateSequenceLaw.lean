/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceIntegral

@[expose] public section

/-!
# The distribution of the number of occupants
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {n : ℕ} {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ}

theorem sum_count_indicator (I : Set Circle) (P : (Fin n → Circle) → ℝ) (x : Fin n → Circle) :
    (∑ k ∈ Finset.range (n + 1), (countSet n k I).indicator P x) = P x := by
  have h : (occupants I x).card ≤ n := by simpa using (occupants I x).card_le_univ
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  rw [Finset.sum_eq_single_of_mem _ hm]
  · exact Set.indicator_of_mem (show x ∈ countSet n (occupants I x).card I from rfl) _
  intro k _ hk
  exact Set.indicator_of_notMem (fun he => hk (Eq.symm he)) _

theorem sum_count_prob (d : CircleData ν P ρ) {I : Set Circle} (hI : MeasurableSet I) :
    (∑ k ∈ Finset.range (n + 1), ∫ x in countSet n k I, P x ∂configBase ν n) = 1 := by
  have hi : Integrable P (configBase ν n) :=
    Integrable.of_integral_ne_zero (d.h1.trans_ne one_ne_zero)
  simp_rw [← integral_indicator (measurable_countSet n _ hI)]
  rw [← integral_finsetSum _ (fun k _ => hi.indicator (measurable_countSet n k hI))]
  simp_rw [sum_count_indicator]
  exact d.h1
end Thermal.Stability.Rate
