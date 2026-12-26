/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleCSSix

/-! # Extract the two order differences with their exact signs

The two order bits select between the two crossing products. Terms
depending on at most one ordering vector disappear. -/

namespace ShuffleCS
open Convexity Finset ComplexConjugate Trigap
open scoped BigOperators
noncomputable section

/-- Evaluate the first four differences with fixed order vectors. -/
def four {A B C D S T : Type*} (f : Six A B C D S T → ℝ)
    (p : Copies A B C D S T) (s : S) (t : T) : ℝ :=
  let δ : (A × B × C × D → ℝ) → (A × A) × (B × B) × (C × C) × (D × D) → ℝ :=
    prepend (prepend (prepend (fun g q => g q.1 - g q.2)))
  δ (fun x => f (x.1,x.2.1,x.2.2.1,x.2.2.2,s,t)) (p.1,p.2.1,p.2.2.1,p.2.2.2.1)

theorem mixed_eq {A B C D S T : Type*} (f : Six A B C D S T → ℝ)
    (p : Copies A B C D S T) :
    mixed f p =
      let s := p.2.2.2.2.1
      let t := p.2.2.2.2.2
      (four f p s.1 t.1 - four f p s.2 t.1) - (four f p s.1 t.2 - four f p s.2 t.2) := by
  rfl

/-- Both bits agree in orders ABCD and CBAD. The other two orders
BACD and CABD use the second product. -/
def entry (u v : ℝ) (s t : Bool) : ℝ := if s = t then u else v

theorem entry_difference (u v : ℝ) (s t : Bool × Bool) :
    (entry u v s.1 t.1 - entry u v s.2 t.1) - (entry u v s.1 t.2 - entry u v s.2 t.2) =
      diff s * diff t * (2 * (u - v)) := by
  rcases s with ⟨a,b⟩
  rcases t with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [entry,diff] <;> ring

variable {A B C D I : Type*} [Fintype I]

/-- Differences of corresponding bits of two copied vectors. -/
def change (s : (I → Bool) × (I → Bool)) (i : I) : ℝ := diff (s.1 i,s.2 i)

/-- Extract the contribution of all same-group table entries. Each of
g and h may be arbitrary and may include a constant term. -/
theorem mixed_order (f : Six A B C D (I → Bool) (I → Bool) → ℝ)
    (p : Copies A B C D (I → Bool) (I → Bool)) (u v : I → ℝ) (g h : (I → Bool) → ℝ)
    (hf : ∀ s t, four f p s t =
      g s + h t + ∑ i, entry (u i) (v i) (s i) (t i)) :
    mixed f p = ∑ i, change p.2.2.2.2.1 i * change p.2.2.2.2.2 i * (2 * (u i - v i)) := by
  rw [mixed_eq]
  dsimp only
  simp only [hf,add_sub_add_comm,sub_self,add_zero,zero_add,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => entry_difference (u i) (v i)
    (p.2.2.2.2.1.1 i,p.2.2.2.2.1.2 i) (p.2.2.2.2.2.1 i,p.2.2.2.2.2.2 i)

end
end ShuffleCS
