-- Documented the definitions for this port.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's proof sources.
-- Port of deprecated names. Same data and conclusions.
import Revisit
import Split
import Rank

-- Credit: @bigdog69-lab
/-! Proofs are read from the low bits. On success the checker returns the
unconsumed part. Zero represents failure. Both branches must succeed. -/
namespace RingsCheck

/-- Decode the selected vertices from a leaf. -/
def bitMask (n d : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight d 1) (Nat.sub (Nat.shiftLeft 1 n) 1)

theorem bitMask_lt (n d : ℕ) : bitMask n d < 2^n := by
  change ((d >>> 1) &&& ((1 <<< n)-1)) < _
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

/-- Check a terminal certificate and return remaining data or zero. -/
def leaf (A : Table) (n w d : ℕ) : ℕ :=
  let m := bitMask n d
  let rest := Nat.shiftRight d (Nat.add n 1)
  if Nat.beq m 0 then
    if circuit A n w rest then
      Nat.shiftRight rest (Nat.mul 4 (Nat.add (Nat.land rest 15) 2))
    else 0
  else if overTurn A n w m then rest else 0

theorem leaf_empty (A : Table) (n w : ℕ) : leaf A n w 0 = 0 := by
  have hz (s : ℕ) : Nat.shiftRight 0 s = 0 := by
    change (0 >>> s) = 0
    rw [Nat.shiftRight_eq_div_pow,Nat.zero_div]
  simp only [leaf,hz,ite_self]

theorem leaf_sound {n : ℕ} {A : Table} {C : Config} {x b : Fin n → ℕ} {w : ℕ}
    (hn : 0 < n) (hv : valid A) (h : candidate C x b) (hx : inside A x w)
    (d : ℕ) : leaf A n w d = 0 := by
  obtain ⟨ho,hd⟩ := h.1.2.2.2
  unfold leaf
  dsimp only
  split
  · split
    · rename_i h1
      exact (circuit_false hv hx hd hn _ h1).elim
    · rfl
  · split
    · rename_i h1
      exact (overTurn_false hv hx ho hd (bitMask_lt _ _) h1).elim
    · rfl

/-- Check both subtrees at each split, returning zero on failure. -/
def tree (A : Table) (C : Config) (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, w, d =>
    if Nat.beq (Nat.land d 1) 0 then leaf A n w d
    else
      let i := Nat.land (Nat.shiftRight d 1) 15
      let rest := Nat.shiftRight d 5
      if Nat.blt i n then
        tree A C n k (rightBox A w i) (tree A C n k (leftBox A w i) rest)
      else if prune A C n w i (Nat.land rest 31) then
        if Nat.beq i 15 then Nat.shiftRight rest 5 else rest
      else 0

theorem tree_empty (A : Table) (C : Config) (n k w : ℕ) : tree A C n k w 0 = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [tree,ite_eq_left (by rfl : Nat.beq (Nat.land 0 1) 0 = true)]
    exact leaf_empty A n w

theorem tree_sound {n : ℕ} {A : Table} {C : Config} {x b : Fin n → ℕ}
    (hn : 0 < n) (hv : valid A) (h : candidate C x b)
    (k w d : ℕ) (hx : inside A x w) : tree A C n k w d = 0 := by
  induction k generalizing w d with
  | zero => rfl
  | succ k ih =>
    rw [tree]
    split
    · exact leaf_sound hn hv h hx d
    dsimp only
    split
    · rename_i hi
      rw [Nat.blt_eq] at hi
      rcases split_inside hv hx hi with hl|hr
      · rw [ih _ _ hl,tree_empty]
      · exact ih _ _ hr
    · split
      · rename_i hp
        exact (prune_ok h hx _ _ hp).elim
      · rfl

theorem checked {n : ℕ} {A : Table} {C : Config} {w : ℕ}
    (hn : 0 < n) (hv : valid A) (fuel d : ℕ) (ok : tree A C n fuel w d = 1) :
    safe n A C w := by
  intro x b h hx
  exact Nat.zero_ne_one ((tree_sound hn hv h _ _ _ hx).symm.trans ok)

end RingsCheck
