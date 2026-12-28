-- Documented the definitions for this port.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's proof sources.
-- Port of deprecated names. Same data and conclusions.
import Validate

-- Credit: @bigdog69-lab
namespace RingsCheck

/-- First subbox at the chosen coordinate. -/
def leftBox (A : Table) (w i : ℕ) := replaceAt w i (leftId A (byteAt w i))
/-- Second subbox at the chosen coordinate. -/
def rightBox (A : Table) (w i : ℕ) := replaceAt w i (rightId A (byteAt w i))

theorem keep_inside {n : ℕ} {A : Table} {x : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (i : Fin n) (v : ℕ)
    (hv' : v < A.width) (ha : low A v ≤ x i) (hb : x i < high A v) :
    inside A x (replaceAt w i.val v) := by
  have ht := hv'.trans_le hv.2.1
  intro j
  by_cases he : j = i
  · subst j
    rw [value_eq w i.val v ht]
    exact ⟨hv',ha,hb⟩
  rw [value_ne w _ v _ ht (fun h => he (Fin.ext h))]
  exact hx j

theorem split_inside {n : ℕ} {A : Table} {x : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) {i : ℕ} (hi : i < n) :
    inside A x (leftBox A w i) ∨ inside A x (rightBox A w i) := by
  let j : Fin n := ⟨i,hi⟩
  obtain ⟨h0,h1,h2⟩ := hx j
  obtain ⟨_,hl,hr,ha,hb,hc⟩ := hv.2.2.2.1 (byteAt w i) h0
  rcases lt_or_ge (x j) (high A (leftId A (byteAt w i))) with h|h
  · exact Or.inl (keep_inside hv hx j _ hl (ha.trans h1) h)
  · exact Or.inr (keep_inside hv hx j _ hr (hb.trans h) (h2.trans_le hc))

theorem safe_split {n : ℕ} {A : Table} {C : Config} {w : ℕ}
    (hv : valid A) (i : ℕ) (hi : i < n)
    (hl : safe n A C (leftBox A w i)) (hr : safe n A C (rightBox A w i)) :
    safe n A C w := by
  intro x b h hx
  exact (split_inside hv hx hi).elim (hl x b h) (hr x b h)

theorem safe_all {n : ℕ} {A : Table} {C : Config}
    (hv : valid A) (hb : C.cap ≤ high A 0) (h : safe n A C 0) :
    ∀ x b : Fin n → ℕ, candidate C x b → False := by
  intro x b hc
  apply h x b hc
  intro i
  rw [byteAt_eq,Nat.zero_div,Nat.zero_mod,hv.2.2.1]
  exact ⟨hv.1,Nat.zero_le _,(hc.1.1 i).trans_le hb⟩

end RingsCheck
