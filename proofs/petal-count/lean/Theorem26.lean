/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalGrowth
import PetalValues
import AmbientRegular

/-! # Theorem 26

The combinatorial conclusions are for all labelled permutations. The unknot
event uses ambient isotopies on the Euclidean three-sphere. Independent
lemmas describe free triangle moves in join coordinates and the hypotheses
needed to transport those moves to another model.
-/

namespace Theorem26

open Finset Filter PetalCyclic PetalArc PetalTriangle PetalGrid PetalSeries
open scoped Topology

/-- Elementary contractions. The same closed-triangle test applies at each step. -/
inductive Move : Set Edge → Set Edge → Prop
  | apex (B : Base) (p : ℕ) (R : Set Edge)
      (free : Free B p R (.vertex B.axis (mark B.x)) (.vertex B.axis (mark B.y))) :
      Move (insert (.ray (pair B.axis B.x p)) (insert (.ray (pair B.axis B.y p)) R))
        (insert (.base B) R)
  | corner (B : Base) (p : ℕ) (R : Set Edge)
      (free : Free B p R (.vertex B.axis (mark B.y)) (.vertex (!B.axis) (mark p))) :
      Move (insert (.base B) (insert (.ray (pair B.axis B.x p)) R))
        (insert (.ray (pair B.axis B.y p)) R)

/-- A triangular boundary, or the one-edge convention for the word of size one. -/
inductive Elementary : Set Edge → Prop
  | triangle (B : Base) (p : ℕ) :
      Elementary {.base B, .ray (pair B.axis B.x p), .ray (pair B.axis B.y p)}
  | segment (e : ℕ × ℕ) : Elementary {.ray e}

/-- A polygon whose class under free triangle moves has an elementary representative. -/
def TrivialClass (S : Set Edge) : Prop :=
  ∃ T, Elementary T ∧ Quot.mk Move S = Quot.mk Move T

theorem elementary_rep {S : Set Edge} (h : Contracts S) : TrivialClass S := by
  induction h with
  | triangle B p => exact ⟨_, .triangle B p, rfl⟩
  | segment e => exact ⟨_, .segment e, rfl⟩
  | apex B p R free _ ih =>
    obtain ⟨T,hT,he⟩ := ih
    exact ⟨T,hT,(Quot.sound (Move.apex B p R free)).trans he⟩
  | corner B p R free _ ih =>
    obtain ⟨T,hT,he⟩ := ih
    exact ⟨T,hT,(Quot.sound (Move.corner B p R free)).trans he⟩

/-- The join polygon of the uniform petal model. -/
def edges {n : ℕ} (w : Equiv.Perm (Fin (2*n+1))) : Set Edge := Edge.ray '' petal w

theorem trivial_of_cancellable {n : ℕ} {w : Equiv.Perm (Fin (2*n+1))} (h : Cancellable w) :
    TrivialClass (edges w) :=
  elementary_rep (petal_reduces (certificate h))

theorem class_bound (n : ℕ) :
    (F (2*n+1) : ℝ) / (2*n+1).factorial ≤
      probability (2*n+1) (fun w => TrivialClass (edges w)) :=
  probability_lower _ _ (fun _ h => elementary_rep (petal_reduces h))

/-- The two explicit all-size bounds in the statement. -/
theorem bounds (n : ℕ) :
    F (2*n+1) ≤ (2*n+1)*4^n*n.factorial*(3*n).choose n ∧
      (2*n+1)*4^n*n.factorial*(3*n).choose n ≤ (2*n+1)*27^n*n.factorial := by
  refine ⟨PetalGrowth.finite n, ?_⟩
  rw [mul_right_comm _ n.factorial, mul_assoc (2*n+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (PetalUpper.base_bound n))

/-- All assertions together, using equally spaced tips and the ranked heights. -/
theorem cancel :
    Tendsto (fun n : ℕ => ((F (2*n+1) : ℝ) / n.factorial) ^ ((n:ℝ)⁻¹)) atTop (𝓝 27) ∧
    (∀ n : ℕ, (F (2*n+1) : ℝ) / (2*n+1).factorial ≤
      probability (2*n+1) (fun w => PetalAmbient.AmbientIsotopic
        (PetalAmbient.CyclicTips.regularStar w) PetalAmbient.greatCircle)) ∧
    (∀ n : ℕ, F (2*n+1) ≤ (2*n+1)*4^n*n.factorial*(3*n).choose n ∧
      (2*n+1)*4^n*n.factorial*(3*n).choose n ≤ (2*n+1)*27^n*n.factorial) ∧
    (∀ N : ℕ, 3 ≤ N → Odd N →
      (2:ℚ) * N = ∑ j ∈ range N, let t := j+1
        (-1:ℚ)^(N-t) * ((N:ℚ)^2 / (t:ℚ)^2 * ∑ s ∈ range (t+1), if Odd s then
          (t.choose s : ℚ) * ((t.factorial : ℚ) / s.factorial) * F s *
            ((PowerSeries.coeff N (U^s * V^(t-s)) : ℤ) : ℚ) else 0)) ∧
    (∀ N : ℕ, 3 ≤ N → PetalRecurrence.term F N N = F N) ∧
    F 1 = 1 ∧ F 3 = 6 ∧ F 5 = 110 ∧ F 7 = 3934 ∧ F 9 = 223470 ∧
      F 11 = 17896406 ∧ F 13 = 1871944750 :=
  ⟨PetalGrowth.growth, PetalAmbient.CyclicTips.regular_probability, bounds, PetalRecurrence.cycliccount,
    PetalRecurrence.last, PetalValues.values⟩

/-- To transport the inequality, only the value on elementary diagrams
and preservation under each local move have to be supplied. -/
theorem transport {κ : Type*} (K : Set Edge → κ) (unknot : κ)
    (base : ∀ S, Elementary S → K S = unknot)
    (invariant : ∀ S T, Move S T → K S = K T) (n : ℕ) :
    (F (2*n+1) : ℝ) / (2*n+1).factorial ≤
      probability (2*n+1) (fun w => K (edges w) = unknot) := by
  apply probability_lower
  intro w hw
  obtain ⟨T,hT,e⟩ := elementary_rep (petal_reduces hw)
  exact (congrArg (Quot.lift K invariant) e).trans (base _ hT)

end Theorem26
