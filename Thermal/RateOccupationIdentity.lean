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
# Counting each cross pair exactly once
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ}

theorem totalPair_align (h : n = k + l) (s : Label n k) (x : Fin n → Circle) :
    totalPair (align h s x) = pairSum x := by
  let e := labelOrder h s
  let a := (align h s x).1
  let b := (align h s x).2
  have ha (i) : x (e (Sum.inl i)) = a i := ((align_coordinates h s x).1 i).symm
  have hb (j) : x (e (Sum.inr j)) = b j := ((align_coordinates h s x).2 j).symm
  have row (r : Fin n) : (∑ j, -log (dist (x r) (x j))) =
      (∑ j, -log (dist (x r) (a j))) + ∑ j, -log (dist (x r) (b j)) := by
    rw [← e.sum_comp (fun j => -log (dist (x r) (x j))), Fintype.sum_sum_type]
    simp_rw [ha, hb]
  have he := pairs_all x
  rw [← e.sum_comp (fun i => ∑ j, -log (dist (x i) (x j))), Fintype.sum_sum_type] at he
  simp_rw [row, ha, hb, Finset.sum_add_distrib, pairs_all] at he
  change 2 * pairSum a + rawCross (a, b) + (rawCross (b, a) + 2 * pairSum b) = _ at he
  rw [rawCross_swap a b] at he
  change pairSum a + pairSum b + rawCross (a, b) = _
  linarith only [he]
end Thermal.Stability.Rate
