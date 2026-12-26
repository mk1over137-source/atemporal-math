/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import ObservableValue

/-! # Reversing the unique visit to a straight side

Only a visit on the reversed side can change its local timestamp at a
genuine crossing. Its adjacent comparisons use the tour index alone.
On a side of zero horizontal width the sign already vanishes. -/

namespace StraightTour
open TourObservable PlaneNull CassonGauss EightTrials

variable {n : ℕ}

private theorem abs_signed (e f : Segment) : |signed e f| ≤ 1 := by
  have h := signed_bound e f
  rw [Real.norm_eq_abs] at h
  exact_mod_cast h

theorem contribution_bound (i : Tuple n) (q : Fin 4 → Segment) :
    |contribution i q| ≤ 1 := by
  unfold contribution hitPair
  split
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_signed _ _) (abs_nonneg _)).trans
      ((one_mul _).trans_le (abs_signed _ _))
  simp

private theorem width {e f : Segment} (h : signed e f ≠ 0) :
    e.1 0 ≠ e.2 0 ∧ f.1 0 ≠ f.2 0 := by
  unfold signed at h
  split at h
  · next hg => exact ⟨hg.1.1,hg.1.2.1⟩
  exact False.elim (h rfl)

private theorem same_line {e : Segment} (he : e.1 0 ≠ e.2 0) :
    intercept e.swap = intercept e ∧ slope e.swap = slope e := by
  have h := (LinkParity.piece_symm he).symm
  exact ⟨congrArg LinkParity.Piece.b h,congrArg LinkParity.Piece.m h⟩

private theorem cut_first {a b : Segment} (h : signed a b ≠ 0) :
    cut a.swap b = cut a b := by
  obtain ⟨hi,hs⟩ := same_line (width h).1
  rw [cut,cut,hi,hs]

private theorem cut_second {a b : Segment} (h : signed a b ≠ 0) :
    cut a b.swap = cut a b := by
  obtain ⟨hi,hs⟩ := same_line (width h).2
  rw [cut,cut,hi,hs]

/-- A single visit contributes one sign change. No regularity assumption
on the segments is required. -/
theorem contribution_neg (i : Tuple n) (q : Fin 4 → Segment) (r : Fin 4)
    (hr : ∀ j, r ≠ j → i r ≠ i j) :
    contribution i (Function.update q r (q r).swap) = -contribution i q := by
  by_cases h : signed (q 2) (q 0) = 0
  · fin_cases r <;> simp [contribution,hitPair,interleaved,event,Function.update,signed_skew.1,
      signed_skew.2,h]
  by_cases k : signed (q 1) (q 3) = 0
  · fin_cases r <;> simp [contribution,hitPair,interleaved,event,Function.update,signed_skew.1,
      signed_skew.2,k]
  fin_cases r
  · have h₀ : i 0 ≠ i 1 := hr 1 (by decide)
    simp [contribution,hitPair,interleaved,event,Function.update,signed_skew.2,
      cut_second h,apply_ite Neg.neg,Prod.Lex.toLex_lt_toLex,h₀]
  · have h₀ : i 0 ≠ i 1 := (hr 0 (by decide)).symm
    have h₁ : i 1 ≠ i 2 := hr 2 (by decide)
    simp [contribution,hitPair,interleaved,event,Function.update,signed_skew.1,
      cut_first k,apply_ite Neg.neg,Prod.Lex.toLex_lt_toLex,h₀,h₁]
  · have h₁ : i 1 ≠ i 2 := (hr 1 (by decide)).symm
    have h₂ : i 2 ≠ i 3 := hr 3 (by decide)
    simp [contribution,hitPair,interleaved,event,Function.update,signed_skew.1,
      cut_first h,apply_ite Neg.neg,Prod.Lex.toLex_lt_toLex,h₁,h₂]
  · have h₂ : i 2 ≠ i 3 := (hr 2 (by decide)).symm
    simp [contribution,hitPair,interleaved,event,Function.update,signed_skew.2,
      cut_second k,apply_ite Neg.neg,Prod.Lex.toLex_lt_toLex,h₂]

end StraightTour
