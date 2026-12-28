-- Documented the definitions for this port.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's proof sources.
-- Port of deprecated names. Same data and conclusions.
import Spec
import Mathlib.Algebra.BigOperators.Fin

-- Credit: @bigdog69-lab
/-! Bounds on base-four radial words under rotations and reversal. -/
namespace RingsCheck

/-- Smallest possible radial index. -/
def loAt (A : Table) (w i : ℕ) : ℕ := low A (byteAt w i)

/-- Largest possible radial index. -/
def hiAt (A : Table) (w i : ℕ) : ℕ := Nat.sub (high A (byteAt w i)) 1

/-- Accumulate radial labels in base four. -/
def digits (t : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (Nat.mul 4 (digits t f n)) (label t (f n))

/-- Count radial indices at least 1162. -/
def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (tally f n) (if Nat.ble 1162 (f n) then 1 else 0)

theorem label_mono (t : ℕ) {x y : ℕ} (h : x ≤ y) : label t x ≤ label t y := by
  unfold label
  split_ifs <;> omega

theorem score_step {n : ℕ} (t : ℕ) (f : Fin (n+1) → ℕ) :
    score t f = 4 * score t (fun i : Fin n => f i.castSucc) + label t (f (Fin.last n)) := by
  unfold score
  rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append]
  rfl

theorem digits_le {n : ℕ} (t : ℕ) (f : ℕ → ℕ) (x : Fin n → ℕ)
    (h : ∀ i : Fin n, f i.val ≤ x i) :
    digits t f n ≤ score t x := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [score_step,digits]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (ih (fun i => x i.castSucc) (fun i => h i.castSucc)))
      (label_mono t (h (Fin.last n)))

theorem le_digits {n : ℕ} (t : ℕ) (f : ℕ → ℕ) (x : Fin n → ℕ)
    (h : ∀ i : Fin n, x i ≤ f i.val) :
    score t x ≤ digits t f n := by
  induction n with
  | zero => simp [score,digits]
  | succ n ih =>
    rw [score_step,digits]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (ih (fun i => x i.castSucc) (fun i => h i.castSucc)))
      (label_mono t (h (Fin.last n)))

theorem tally_le {n : ℕ} (f : ℕ → ℕ) (x : Fin n → ℕ)
    (h : ∀ i : Fin n, f i.val ≤ x i) :
    tally f n ≤ (Finset.univ.filter (fun i => 1162 ≤ x i)).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,tally]
    refine Nat.add_le_add (ih (fun i => x i.castSucc) (fun i => h i.castSucc)) ?_
    have h1 : f n ≤ x (Fin.last n) := h (Fin.last n)
    simp only [Nat.ble_eq]
    split_ifs <;> omega

/-- Cyclic index with optional reversal. -/
def shifted (n p : ℕ) (rev : Bool) (i : ℕ) : ℕ :=
  let j := if rev then Nat.sub n (Nat.add i 1) else i
  let k := Nat.add p j
  if Nat.blt k n then k else Nat.sub k n

/-- Exclusion by a smaller score in a different order. -/
def rejectWord (A : Table) (C : Config) (n w p : ℕ) (rev : Bool) : Bool :=
  Nat.blt p n &&
    Nat.blt (digits C.threshold (fun i => hiAt A w (shifted n p rev i)) n)
      (digits C.threshold (loAt A w) n)

theorem word_ok {n : ℕ} {A : Table} {C : Config} {x b : Fin n → ℕ} {w : ℕ}
    (h : candidate C x b) (hx : inside A x w) (p : ℕ) (rev : Bool)
    (hr : rejectWord A C n w p rev = true) : False := by
  simp only [rejectWord,Bool.and_eq_true,Nat.blt_eq] at hr
  let q : Fin n := ⟨p,hr.1⟩
  have hmin := h.1.2.2.1 q
  have hl := digits_le C.threshold (loAt A w) x (fun i => (hx i).2.1)
  have hu (i : Fin n) : x i ≤ hiAt A w i.val := Nat.le_sub_one_of_lt (hx i).2.2
  cases rev with
  | false =>
    apply (not_lt_of_ge (hl.trans hmin.1)) (lt_of_le_of_lt ?_ hr.2)
    apply le_digits
    intro i
    simpa only [Function.comp_apply,shifted,Bool.false_eq_true,ite_false,Nat.blt_eq,roll,q,
      Nat.add_eq,Nat.sub_eq] using hu (roll q i)
  | true =>
    apply (not_lt_of_ge (hl.trans hmin.2)) (lt_of_le_of_lt ?_ hr.2)
    apply le_digits
    intro i
    simpa only [shifted,ite_true,Nat.blt_eq,roll,q,Fin.val_rev,Nat.add_eq,Nat.sub_eq] using
      hu (roll q i.rev)

/-- Test a specified reason for discarding a box. -/
def prune (A : Table) (C : Config) (n w kind arg : ℕ) : Bool :=
  if Nat.beq kind 12 then Nat.blt C.quota (tally (loAt A w) n)
  else if Nat.beq kind 13 then
    Nat.blt C.upper 256 &&
      Nat.ble C.upper ((digits C.threshold (loAt A w) n) / 4^(n-4))
  else if Nat.beq kind 14 then
    Nat.blt ((digits C.threshold (hiAt A w) n) / 4^(n-4)) C.lower
  else rejectWord A C n w (Nat.land arg 15) (Nat.ble 16 arg)

theorem prune_ok {n : ℕ} {A : Table} {C : Config} {x b : Fin n → ℕ} {w : ℕ}
    (h : candidate C x b) (hx : inside A x w) (kind arg : ℕ)
    (hp : prune A C n w kind arg = true) : False := by
  have lo (i : Fin n) : loAt A w i.val ≤ x i := (hx i).2.1
  have hi (i : Fin n) : x i ≤ hiAt A w i.val := Nat.le_sub_one_of_lt (hx i).2.2
  unfold prune at hp
  split at hp
  · rw [Nat.blt_eq] at hp
    exact (not_lt_of_ge ((tally_le _ _ lo).trans h.1.2.1)) hp
  split at hp
  · rw [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hp
    exact (not_lt_of_ge (hp.2.trans (Nat.div_le_div_right (digits_le C.threshold _ _ lo))))
      (h.2.2 hp.1)
  split at hp
  · rw [Nat.blt_eq] at hp
    exact (not_lt_of_ge (h.2.1.trans (Nat.div_le_div_right (le_digits C.threshold _ _ hi)))) hp
  exact word_ok h hx _ _ hp

end RingsCheck
