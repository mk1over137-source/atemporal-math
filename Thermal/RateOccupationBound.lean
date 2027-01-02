/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationData

@[expose] public section

/-!
# Uniform lower bounds on the three pieces

The circle diameter bounds the negative parts. No moments of individual terms are assumed.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ}

theorem rawCross_floor (z : (Fin k → Circle) × (Fin l → Circle)) :
    -(k * (l : ℝ) * log 2) ≤ rawCross z := by
  calc
    _ = ∑ _i : Fin k, ∑ _j : Fin l, -log 2 := by simp; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact neg_le_neg (sub_nonneg.mp (crossLog_nonneg _ _))

theorem pairs_floor (x : Fin n → Circle) :
    -((n : ℝ) * n * log 2) / 2 ≤ pairSum x := by
  have h := rawCross_floor (x, x)
  change _ ≤ ∑ i, ∑ j, -log (dist (x i) (x j)) at h
  rw [pairs_all] at h
  linarith only [h]

theorem rawCross_measurable :
    Measurable (rawCross (k := k) (l := l)) := by
  unfold rawCross
  fun_prop

theorem pairs_measurable : Measurable (pairSum (X := Circle) (n := n)) := by
  unfold pairSum
  fun_prop

theorem totalPair_measurable : Measurable (totalPair (k := k) (l := l)) :=
  ((pairs_measurable.comp measurable_fst).add
    (pairs_measurable.comp measurable_snd)).add rawCross_measurable
end Thermal.Stability.Rate
