-- Documented the definitions for this port.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's proof sources.
-- Port of deprecated names. Same data and conclusions.
import Validate

-- Credit: @bigdog69-lab
/-! A bit mask chooses a cyclic subsequence. Read it backwards,
charging the wrap from the greatest selected index to the least once. -/
namespace RingsCheck

/-- Clear the highest selected index. -/
def tailBits (m : ℕ) : ℕ := Nat.sub m (Nat.shiftLeft 1 (Nat.log2 m))

theorem tail_lt {m : ℕ} (h : m ≠ 0) : tailBits m < 2^(Nat.log2 m) := by
  have he := Nat.lt_log2_self (n := m)
  rw [pow_succ] at he
  have hl := Nat.log2_self_le h
  change m - (1 <<< Nat.log2 m) < _
  rw [Nat.shiftLeft_eq,one_mul]
  omega

/-- Accumulate bounds on a closed walk. -/
def walk (A : Table) (w f : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, m, last =>
    if Nat.beq m 0 then weight A f last else
    let c := byteAt w (Nat.log2 m)
    Nat.add (weight A c last) (walk A w f fuel (tailBits m) c)

/-- Test whether the selected cycle exceeds one turn. -/
def overTurn (A : Table) (n w m : ℕ) : Bool :=
  if Nat.beq m 0 then false else
  let c := byteAt w (Nat.log2 m)
  Nat.ble 131073 (walk A w c n (tailBits m) c)

theorem walk_le {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hb : ordered b) (hd : directed x b)
    (fuel : ℕ) (j i : Fin n) (hi : i ≤ j) (m : ℕ) (hm : m < 2^i.val) :
    b j + walk A w (byteAt w j.val) fuel m (byteAt w i.val) ≤ b i + 131072 := by
  induction fuel generalizing i m with
  | zero =>
    rw [walk]
    have := hb.2 j
    omega
  | succ fuel ih =>
    rw [walk]
    split
    · simpa only [ite_eq_left hi] using interval_gap hv hx hd j i
    · rename_i h
      have hn : m ≠ 0 := by
        intro hz
        subst m
        exact h rfl
      have hk : Nat.log2 m < i.val := (Nat.log2_lt hn).mpr hm
      let k : Fin n := ⟨Nat.log2 m, hk.trans i.isLt⟩
      have hki : k < i := hk
      have h1 := ih k (hki.le.trans hi) (tailBits m) (tail_lt hn)
      have h2 := interval_gap hv hx hd k i
      rw [ite_eq_right (not_le.mpr hki),Nat.add_zero] at h2
      change b j + (weight A (byteAt w k.val) (byteAt w i.val) +
        walk A w (byteAt w j.val) fuel (tailBits m) (byteAt w k.val)) ≤ b i + 131072
      omega

theorem overTurn_false {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hb : ordered b) (hd : directed x b)
    {m : ℕ} (hm : m < 2^n) (ho : overTurn A n w m = true) : False := by
  unfold overTurn at ho
  split at ho
  · contradiction
  · rename_i h
    have hn : m ≠ 0 := by
      intro hz
      subst m
      exact h rfl
    let j : Fin n := ⟨Nat.log2 m, (Nat.log2_lt hn).mpr hm⟩
    have h1 := walk_le hv hx hb hd n j j le_rfl (tailBits m) (tail_lt hn)
    change Nat.ble 131073 (walk A w (byteAt w j.val) n (tailBits m) (byteAt w j.val)) = true at ho
    rw [Nat.ble_eq] at ho
    omega

end RingsCheck
