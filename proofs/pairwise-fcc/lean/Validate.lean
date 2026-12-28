-- Documented the definitions for this port.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's proof sources.
-- Port of deprecated names. Same data and conclusions.
import Spec

-- Credit: @bigdog69-lab
namespace RingsCheck

/-- Apply a test to all smaller indices. -/
def below (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => test k && below test k

theorem below_ok {test : ℕ → Bool} {k : ℕ} (h : below test k = true) :
    ∀ i, i < k → test i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [below,Bool.and_eq_true] at h
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|ht
    · exact h.1
    exact ih h.2 _ ht

/-- Decide the subdivision conditions. -/
def checkChild (A : Table) (i : ℕ) : Bool :=
  @decide (validChild A i) (by unfold validChild; infer_instance)

/-- Decide the corner conditions. -/
def checkPair (A : Table) (i j : ℕ) : Bool :=
  @decide (approved A i j) (by unfold approved certify allowed; infer_instance)

/-- Test a block of rows. -/
def soundRows (A : Table) (startRow count : ℕ) : Bool :=
  below (fun i => below (checkPair A (startRow + i)) A.width) count

/-- Approval of all entries in a row range. -/
def rows (A : Table) (first count : ℕ) : Prop :=
  ∀ i, first ≤ i → i < first + count → ∀ j, j < A.width → approved A i j

theorem rows_ok {A : Table} {first count : ℕ} (h : soundRows A first count = true) :
    rows A first count := by
  intro i h1 h2 j h3
  have hi := below_ok h (i-first) (by omega)
  have hh := below_ok hi j h3
  change checkPair A (first + (i-first)) j = true at hh
  rw [Nat.add_sub_of_le h1] at hh
  unfold checkPair at hh
  exact @of_decide_eq_true (approved A i j) (by unfold approved certify allowed; infer_instance) hh

theorem rows_join {A : Table} {a b c : ℕ}
    (h : rows A a b) (k : rows A (a+b) c) : rows A a (b+c) := by
  intro i hi hi'
  rcases lt_or_ge i (a+b) with l|l
  · exact h i hi l
  exact k i l (by omega)

/-- Check width, initial endpoint and child conditions. -/
def localOK (A : Table) : Bool :=
  decide (0 < A.width ∧ A.width ≤ 256 ∧ low A 0 = 0) && below (checkChild A) A.width

theorem validate {A : Table} (h : localOK A = true) (hz : rows A 0 A.width) :
    valid A := by
  rw [localOK,Bool.and_eq_true] at h
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true h.1
  refine ⟨ha,hb,hc,?_,fun u hu => hz u (Nat.zero_le u) (by simpa using hu)⟩
  intro u hu
  have ht := below_ok h.2 u hu
  unfold checkChild at ht
  exact @of_decide_eq_true (validChild A u) (by unfold validChild; infer_instance) ht

theorem weight_le (A : Table) (u v : ℕ) : weight A u v ≤ 131072 := by
  change ((A.gaps >>> (17 * (A.width*u+v))) &&& (2^17-1)) ≤ 2^17
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_lt _ (by decide : 0 < 2^17)).le

theorem interval_gap {n : ℕ} {A : Table} {x b : Fin n → ℕ} {w : ℕ}
    (hv : valid A) (hx : inside A x w) (hd : directed x b) (i j : Fin n) :
    b i + weight A (byteAt w i.val) (byteAt w j.val) ≤
      b j + (if j ≤ i then 131072 else 0) := by
  have hi := hx i
  have hj := hx j
  by_cases he : i = j
  · subst j
    simp only [le_refl,ite_true]
    exact Nat.add_le_add_left (weight_le _ _ _) _
  have hij := hd i j he _ _ _ _ _ (hv.2.2.2.1 _ hi.1).1 (hv.2.2.2.1 _ hj.1).1
    (weight_le A _ _) hi.2.1 hi.2.2 hj.2.1 hj.2.2 (hv.2.2.2.2 _ hi.1 _ hj.1)
  split_ifs at hij ⊢ <;> omega

end RingsCheck
