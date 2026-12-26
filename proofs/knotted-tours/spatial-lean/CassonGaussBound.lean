/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CassonGaussShuffle
import EightTrialsEuclid

/-! # Concentration on uniform tours from the interleaved crossing expansion -/

open Finset Equiv EightTrials PassageAtoms Exchange FiniteAtoms

namespace CassonGauss

noncomputable section

variable {α G : Type*} [AddCommGroup G]

/-- The three edges between the fixed endpoints of one block. -/
def path (A : α → α → G) (x : Fin 4 → α) (b : Bool) : G :=
  if b then A (x 0) (x 1) + A (x 1) (x 2) + A (x 2) (x 3)
  else A (x 0) (x 2) + A (x 2) (x 1) + A (x 1) (x 3)

private theorem cycle_sub (A B : α → α → G) (x : Fin 4 → α) :
    cycle A x - cycle B x = cycle (A-B) x := by
  simp only [cycle, Pi.sub_apply]
  abel

variable {n : ℕ}

/-- Total signed overcrossings from the internal edges of one block
to those of a second block. -/
def pair (C : Cross (Fin n)) (ω : Perm (Fin n)) (i j : Block n) (a b : Bool) : ℝ :=
  (path (path C (ω ∘ place i) a) (ω ∘ place j) b : ℤ)

theorem mixed_pair (C : Cross (Fin n)) (ω : Perm (Fin n)) (i : Fin (n/8)) :
    mixed (pair C ω (lo i) (hi i)) = exchange C (labels i ω) := by
  have h₁ : (fun j : Fin 4 => labels i ω ⟨j.val,by omega⟩) = ω ∘ place (lo i) := by
    funext j
    fin_cases j <;> rfl
  have h₂ : (fun j : Fin 4 => labels i ω ⟨j.val+4,by omega⟩) = ω ∘ place (hi i) := by
    funext j
    fin_cases j <;> rfl
  unfold EightTrials.exchange mixed
  rw [h₁, h₂]
  simp only [pair, ← Int.cast_sub]
  exact congrArg (Int.cast (R := ℝ))
    (cycle_sub (path C (ω ∘ place (lo i)) true) (path C (ω ∘ place (lo i)) false)
      (ω ∘ place (hi i)))

/-- The four distinct blocks carry the under/over pattern. All other
terms can read at most three blocks. -/
def Expansion (C : Cross (Fin n)) (A : Perm (Fin n) → ℝ) : Prop :=
  ∀ ω, ∃ R, Short R ∧ (fun x => A (shuffle x ω)) =
    (R + ordered (pair (EightTrials.transpose C) ω) (pair C ω)) ∘ state

private theorem successes (C : Cross (Fin n)) (ω : Perm (Fin n)) :
    EightTrials.count (fun e => decide (exchange C e ≠ 0)) (n/8) ω =
    #{i | exchange C (labels i ω) ≠ 0} := by
  rw [EightTrials.count, ← Fin.sum_univ_eq_sum_range, card_filter]
  apply sum_congr rfl
  intro i _
  simp [i.isLt, Bool.toNat]

theorem Expansion.faces {C : Cross (Fin n)} {A : Perm (Fin n) → ℝ}
    (h : Expansion C A) (hs : Reciprocal C) (ω : Perm (Fin n)) :
    MixedWalsh.Faces (fun x => A (shuffle x ω))
      (EightTrials.count (fun e => decide (exchange C e ≠ 0)) (n/8) ω) := by
  obtain ⟨R, hR, he⟩ := h ω
  rw [successes]
  refine CassonGauss.faces hR he _ ?_
  intro i hi
  rw [mixed_pair, mixed_pair, hs]
  simpa using (mem_filter.mp hi).2

variable {C : Cross (Fin n)} {D : Fin n → Fin n → ZMod 2}
  {W : Finset (Fin n) → Fin n → ZMod 2} {P : TriangleRank.Link (Fin n)}

theorem Expansion.pointwise (hn : 0 < n) {A : Perm (Fin n) → ℝ}
    (hd : LinkParity.Diagram D W P) (hs : Signed C P) (hr : Reciprocal C)
    (h : Expansion C A) (u : ℝ) :
    tail (n/8) / 16 ≤ 1 - mass A u ∧ mass A u ^ 2 < 1032696 / (5 * n) := by
  have H := MixedWalsh.finiteprop hn (signed_trials hd hs)
    (A := fun ω z => A (shuffle z ω)) (h.faces hr) u
  simpa only [unchanged] using H

theorem Expansion.away (hn : 16 ≤ n) {A : Perm (Fin n) → ℝ}
    (hd : LinkParity.Diagram D W P) (hs : Signed C P) (hr : Reciprocal C)
    (h : Expansion C A) (u : ℝ) :
    1/840 < 1 - mass A u := by
  apply lt_of_lt_of_le _ (h.pointwise (by omega) hd hs hr u).1
  linarith [tail_two, tail_mono (show 2 ≤ n/8 by omega)]

theorem Expansion.finite (hn : 0 < n) {A : Perm (Fin n) → ℝ}
    (hd : LinkParity.Diagram D W P) (hs : Signed C P) (hr : Reciprocal C)
    (h : Expansion C A) :
    tail (n/8) / 16 ≤ 1 - MixedWalsh.pStar A ∧
      MixedWalsh.pStar A ^ 2 ≤ 1032696 / (5 * n) := by
  have H := MixedWalsh.pStar_bounds hn (signed_trials hd hs)
    (A := fun ω z => A (shuffle z ω)) (h.faces hr)
  simpa only [MixedWalsh.pStar, unchanged] using H

theorem Expansion.bounds (hn : 0 < n) {A : Perm (Fin n) → ℝ}
    {x : Fin n → PlaneNull.Point} (hx : Function.Injective (fun i => x i 0))
    (hy : LinkParity.Projected x) (hz : PlaneNull.GeneralPosition x)
    (h : Expansion (oriented x) A) :
    tail (n/8) / 16 ≤ 1 - MixedWalsh.pStar A ∧
      MixedWalsh.pStar A ^ 2 ≤ 1032696 / (5 * n) := by
  obtain ⟨_, _, _, hd, hs, hr⟩ := euclidean x hx hy hz
  exact h.finite hn hd hs hr

end
end CassonGauss
