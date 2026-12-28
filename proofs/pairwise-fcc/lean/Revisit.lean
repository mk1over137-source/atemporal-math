-- Documented the definitions for this port.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's proof sources.
-- Port of deprecated names. Same data and conclusions.
import Cycle

-- Credit: @bigdog69-lab
/-! Some contradictory cycles go around the circle more than once.
For each edge add a turn if the index increases. The resulting cost
is bounded by one turn plus the increase in longitude. -/
namespace RingsCheck

/-- Angular contribution adjusted for index order. -/
def fee (A : Table) (w i j : ℕ) : ℕ :=
  weight A (byteAt w i) (byteAt w j) + if i < j then 131072 else 0

/-- Decode a vertex modulo the size of the configuration. -/
def indexOf (n data : ℕ) : ℕ := Nat.mod (Nat.land data 15) n

/-- Accumulate directed contributions with possible repetitions. -/
def chain (A : Table) (n w first : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,last,_ => fee A w first last
  | k+1,last,data =>
    let j := indexOf n data
    fee A w j last + chain A n w first k j (Nat.shiftRight data 4)

/-- Test the encoded circuit. -/
def circuit (A : Table) (n w data : ℕ) : Bool :=
  let k := Nat.land data 15
  let first := indexOf n (Nat.shiftRight data 4)
  Nat.blt ((k+1)*131072) (chain A n w first k first (Nat.shiftRight data 8))

theorem fee_le {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hd : directed x b) (i j : Fin n) :
    b i + fee A w i.val j.val ≤ b j + 131072 := by
  have h := interval_gap hv hx hd i j
  unfold fee
  split_ifs at h ⊢ <;> omega

theorem chain_le {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hd : directed x b)
    (first last : Fin n) (k data : ℕ) :
    b first + chain A n w first.val k last.val data ≤ b last + (k+1)*131072 := by
  induction k generalizing last data with
  | zero => exact fee_le hv hx hd first last
  | succ k ih =>
    let j : Fin n := ⟨indexOf n data,Nat.mod_lt _ (Nat.zero_le first.val |>.trans_lt first.isLt)⟩
    have h1 := fee_le hv hx hd j last
    have h2 := ih j (Nat.shiftRight data 4)
    change b first + (fee A w j.val last.val +
      chain A n w first.val k j.val (Nat.shiftRight data 4)) ≤ _
    omega

theorem circuit_false {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hd : directed x b)
    (hn : 0 < n) (data : ℕ) (hc : circuit A n w data = true) : False := by
  let k := Nat.land data 15
  let j : Fin n := ⟨indexOf n (Nat.shiftRight data 4),Nat.mod_lt _ hn⟩
  have h := chain_le hv hx hd j j k (Nat.shiftRight data 8)
  change Nat.blt ((k+1)*131072)
    (chain A n w j.val k j.val (Nat.shiftRight data 8)) = true at hc
  rw [Nat.blt_eq] at hc
  omega

end RingsCheck
