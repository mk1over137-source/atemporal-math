/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountMain

@[expose] public section

/-!
# Cross interaction of two ordered blocks

Use the real logarithm with zero on the diagonal and no assumptions on ties.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ}

/-- Unshifted interaction with each cross pair counted once. -/
def rawCross (z : (Fin k → Circle) × (Fin l → Circle)) : ℝ :=
  ∑ i, ∑ j, -log (dist (z.1 i) (z.2 j))

/-- Full unsplit energy expressed on block configurations. -/
def totalPair (z : (Fin k → Circle) × (Fin l → Circle)) : ℝ :=
  pairSum z.1 + pairSum z.2 + rawCross z

theorem pairs_all (x : Fin n → Circle) :
    (∑ i, ∑ j, -log (dist (x i) (x j))) = 2 * pairSum x := by
  rw [← Cayley.ordered_sum]
  simp [Finset.sum_erase_eq_sub]

theorem rawCross_swap (x : Fin k → Circle) (y : Fin l → Circle) :
    rawCross (y, x) = rawCross (x, y) := by
  unfold rawCross
  rw [Finset.sum_comm]
  simp_rw [dist_comm (y _) (x _)]
end Thermal.Stability.Rate
