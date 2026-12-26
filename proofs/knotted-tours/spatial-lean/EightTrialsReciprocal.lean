/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import EightTrialsSigned

/-! # Reciprocity for oriented exchange links

A difference of two crossing tables that is a sum of endpoint differences
in the respective edges vanishes on any two closed exchange cycles. The
two blocks of a trial have disjoint labels, so the endpoint formula is
needed only for independent edges.
-/

namespace EightTrials

/-- Reverse the order in which the two edges are tested. -/
def transpose {α : Type*} (A : Cross α) : Cross α := fun a b c d => A c d a b

/-- Symmetry of every exchange link under swapping the two cycles. -/
def Reciprocal {n : ℕ} (A : Cross (Fin n)) : Prop :=
  ∀ e : Fin 8 ↪ Fin n, exchange (transpose A) e = exchange A e

/-- Endpoint identities for the signed difference of the two crossing tests. -/
def EndpointRule {α : Type*} (A : Cross α) : Prop :=
  ∃ F G : α → α → α → ℤ, ∀ a b c d, [a,b,c,d].Nodup →
    A a b c d - A c d a b = F a b c - F a b d + (G c d a - G c d b)

private theorem line {α : Type*} {A : Cross α} {F G : α → α → α → ℤ}
    (h : ∀ a b c d, [a,b,c,d].Nodup →
      A a b c d - A c d a b = F a b c - F a b d + (G c d a - G c d b))
    (x : Fin 4 → α) (c d : α) (hd : ∀ i j, i ≠ j → [x i,x j,c,d].Nodup) :
    cycle A x c d - cycle (transpose A) x c d =
      cycle F x c - cycle F x d := by
  have h₁ := h _ _ _ _ (hd 0 1 (by decide))
  have h₂ := h _ _ _ _ (hd 1 2 (by decide))
  have h₃ := h _ _ _ _ (hd 2 3 (by decide))
  have h₄ := h _ _ _ _ (hd 0 2 (by decide))
  have h₅ := h _ _ _ _ (hd 2 1 (by decide))
  have h₆ := h _ _ _ _ (hd 1 3 (by decide))
  simp only [cycle,transpose,Pi.add_apply,Pi.sub_apply]
  omega

theorem reciprocal {n : ℕ} {A : Cross (Fin n)} (h : EndpointRule A) : Reciprocal A := by
  obtain ⟨F,G,h⟩ := h
  intro e
  let x : Fin 4 → Fin n := fun i => e ⟨i.val,by omega⟩
  let y : Fin 4 → Fin n := fun i => e ⟨i.val+4,by omega⟩
  have ne (u v : Fin 4) (hu : u ≠ v) (i j : Fin 4) (hi : i ≠ j) :
      [x i,x j,y u,y v].Nodup := by
    simp [x,y,Fin.ext_iff] at *
    omega
  have step (u v : Fin 4) (hu : u ≠ v) := line h x _ _ (ne u v hu)
  have h₁ := step 0 1 (by decide)
  have h₂ := step 1 2 (by decide)
  have h₃ := step 2 3 (by decide)
  have h₄ := step 0 2 (by decide)
  have h₅ := step 2 1 (by decide)
  have h₆ := step 1 3 (by decide)
  change cycle (cycle (transpose A) x) y = cycle (cycle A x) y
  generalize cycle (transpose A) x = B, cycle A x = C at *
  unfold cycle
  omega

end EightTrials
