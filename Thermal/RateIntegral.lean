/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplit

@[expose] public section

/-!
# Marking a single missed coordinate

Restrict only the indicated factor of a product. A configuration with
several misses can contribute to several summands in the upper bound.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {n : ℕ} {I : Fin n → Set Circle} {f : Fin n → Circle → ℝ}
  {x : Fin n → Circle}

/-- Change the jth factor to its restriction to I j. -/
def marked (I : Fin n → Set Circle) (f : Fin n → Circle → ℝ) (j k : Fin n) :=
  if k = j then (I k).indicator (f k) else f k

theorem marked_nonneg (I : Fin n → Set Circle) (hf : ∀ k z, 0 ≤ f k z) (j k : Fin n)
    (z : Circle) : 0 ≤ marked I f j k z := by
  unfold marked
  split
  · exact indicator_nonneg (fun y _ => hf k y) _
  · exact hf _ _

theorem marked_eq (f : Fin n → Circle → ℝ) {j : Fin n} (hj : x j ∈ I j) :
    (∏ k, marked I f j k (x k)) = ∏ k, f k (x k) := by
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases he : k = j
  · subst k
    simp [marked, hj]
  · simp [marked, he]

theorem product_union (hf : ∀ k z, 0 ≤ f k z) (h : ∃ j, x j ∈ I j) :
    (∏ k, f k (x k)) ≤ ∑ j, ∏ k, marked I f j k (x k) := by
  obtain ⟨j, hj⟩ := h
  exact (marked_eq f hj).symm.le.trans (Finset.single_le_sum
    (fun i _ => Finset.prod_nonneg fun k _ => marked_nonneg I hf i k (x k))
    (Finset.mem_univ j))

end Thermal.Stability.Rate
