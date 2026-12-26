/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Abel
import Mathlib.Order.OrderDual

/-! # The based two-arrow sum and smoothing

The two visits to an oriented crossing have a linear order from the
basepoint. The contribution of a pair is their sign product in the order
under, over, over, under, with alternating crossing labels.

Switching a crossing changes the sum by its signed directed linking count
in the smoothing. The identity holds already for abstract arrows.
-/

namespace GaussFormula

/-- A directed crossing with a time for each visit. -/
structure Arrow (α : Type*) where
  /-- Time of the underpass. -/
  under : α
  /-- Time of the overpass. -/
  over : α
  /-- Oriented writhe. -/
  sign : ℤ

variable {α : Type*}

/-- Toggle the overpass and negate the sign. -/
def switched (x : Arrow α) : Arrow α := ⟨x.over,x.under,-x.sign⟩

theorem switched_twice (x : Arrow α) : switched (switched x) = x := by simp [switched]

variable [LinearOrder α]

/-- The sign product for the indicated alternating order, zero otherwise. -/
def term (x y : Arrow α) : ℤ :=
  if x.under < y.over ∧ y.over < x.over ∧ x.over < y.under then x.sign * y.sign else 0

/-- Sum over the two ordered arrow labels. -/
def value (d : List (Arrow α)) : ℤ := (d.map fun x => (d.map (term x)).sum).sum

/-- The contribution with one arrow fixed, in either role. -/
def joint (x y : Arrow α) : ℤ := term x y + term y x

theorem value_perm {d e : List (Arrow α)} (h : d.Perm e) : value d = value e := by
  rw [value,value,(h.map _).sum_eq]
  apply congrArg List.sum
  exact List.map_congr_left fun x _ => (h.map (term x)).sum_eq

theorem value_cons (x : Arrow α) (d : List (Arrow α)) :
    value (x :: d) = value d + (d.map (joint x)).sum := by
  have h : term x x = 0 := by
    unfold term
    split
    · grind
    rfl
  simp only [value,List.map_cons,List.sum_cons,h,zero_add,List.sum_map_add]
  have e : joint x = fun y => term x y + term y x := rfl
  rw [e, List.sum_map_add]
  abel

/-- Descending diagrams have no first visit under an overpass. -/
def Descending (d : List (Arrow α)) : Prop := ∀ x ∈ d, x.over ≤ x.under

theorem value_descending {d : List (Arrow α)} (h : Descending d) : value d = 0 := by
  refine List.sum_eq_zero ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  refine List.sum_eq_zero ?_
  intro w hw
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hw
  exact ite_eq_right (fun e => (not_lt.mpr (h x hx)) (e.1.trans e.2.1))

/-- The overpass of y belongs to the open arc between the two visits of
x, while the underpass belongs to the complementary open arc. These arcs
become the two components in the oriented smoothing at x. -/
def straddles (x y : Arrow α) : Prop :=
  let a := min x.under x.over
  let b := max x.under x.over
  a < y.over ∧ y.over < b ∧ (y.under < a ∨ b < y.under)

open scoped Classical

/-- Directed crossing weight between the smoothed components. -/
noncomputable def linkTerm (x y : Arrow α) : ℤ :=
  if straddles x y then y.sign else 0

/-- Count the overcrossings of the interval component with the rest. -/
noncomputable def smoothing (x : Arrow α) (d : List (Arrow α)) : ℤ := (d.map (linkTerm x)).sum

theorem component_swap {x y : Arrow α} (h : straddles x y) :
    ¬straddles x (switched y) := by
  simp only [straddles,switched] at *
  grind

private theorem positive_order {x : Arrow α} (h : x.under ≤ x.over) (y : Arrow α) :
    joint x y = joint (switched x) y + x.sign * linkTerm x y := by
  simp only [joint,term,switched,linkTerm,straddles,min_eq_left h,max_eq_right h]
  grind

theorem difference (x y : Arrow α) :
    joint x y = joint (switched x) y + x.sign * linkTerm x y := by
  rcases le_total x.under x.over with h|h
  · exact positive_order h y
  have he : linkTerm (switched x) y = linkTerm x y := by
    simp only [linkTerm,straddles,switched,min_comm x.over,max_comm x.over]
    grind
  have eq := positive_order (x := switched x) h y
  rw [switched_twice,he] at eq
  rw [eq,show (switched x).sign = -x.sign from rfl,neg_mul]
  abel

theorem switch_cons (x : Arrow α) (d : List (Arrow α)) :
    value (x :: d) - value (switched x :: d) = x.sign * smoothing x d := by
  have eq : joint x = fun y => joint (switched x) y + x.sign * linkTerm x y :=
    funext (difference x)
  rw [value_cons,value_cons,eq,List.sum_map_add,List.sum_map_mul_left,smoothing]
  abel

/-- Skein difference at any chosen crossing, with no planarity or
realisability assumption on the list. -/
theorem switch_skein (a b : List (Arrow α)) (x : Arrow α) :
    value (a ++ x :: b) - value (a ++ switched x :: b) = x.sign * smoothing x (a ++ b) := by
  rw [value_perm List.perm_middle,value_perm (List.perm_middle (a := switched x)),switch_cons]

omit [LinearOrder α] in
/-- Scan the word once, switching each arrow failing a prescribed test.
The prefix already passes the test. This works both for descending knot
diagrams and for separating the two components of a smoothing. -/
theorem switch_induction {S P : List (Arrow α) → Prop} {good : Arrow α → Prop}
    (flip : ∀ x, ¬ good x → good (switched x))
    (close : ∀ a b x, S (a ++ x :: b) → ¬good x → S (a ++ switched x :: b))
    (base : ∀ d, S d → (∀ x ∈ d, good x) → P d)
    (step : ∀ a b x, S (a ++ x :: b) → ¬good x → P (a ++ switched x :: b) → P (a ++ x :: b))
    {d : List (Arrow α)} (hd : S d) : P d := by
  have aux (b a : List (Arrow α)) (ha : ∀ x ∈ a, good x) (h : S (a ++ b)) : P (a ++ b) := by
    induction b generalizing a with
    | nil =>
      rw [List.append_nil] at h ⊢
      exact base _ h ha
    | cons x b ih =>
      have nextStep (y : Arrow α) (hy : good y) (hs : S (a ++ y :: b)) :
          P (a ++ y :: b) := by
        have hg : ∀ t ∈ a ++ [y], good t := by
          intro t ht
          rcases List.mem_append.mp ht with e|e
          · exact ha _ e
          rwa [List.mem_singleton.mp e]
        simpa using ih (a ++ [y]) hg (by simpa using hs)
      by_cases hx : good x
      · exact nextStep x hx h
      exact step _ _ _ h hx (nextStep _ (flip _ hx) (close _ _ _ h hx))
  exact aux d [] (by simp) hd

/-- The descending initial condition and crossing-change rule characterize
the two-arrow formula on any family closed under crossing switches. -/
theorem determined {S : List (Arrow α) → Prop} (f : List (Arrow α) → ℤ)
    (close : ∀ a b x, S (a ++ x :: b) → S (a ++ switched x :: b))
    (base : ∀ d, S d → Descending d → f d = 0)
    (step : ∀ a b x, S (a ++ x :: b) →
      f (a ++ x :: b) - f (a ++ switched x :: b) = x.sign * smoothing x (a ++ b))
    {d : List (Arrow α)} (hd : S d) : f d = value d := by
  refine switch_induction (P := fun e => f e = value e) (good := fun x => x.over ≤ x.under)
    (fun _ h => le_of_not_ge h) (fun a b x h _ => close a b x h)
    (fun e he h => (base e he h).trans (value_descending h).symm) ?_ hd
  intro a b x hs _ ih
  have e := (step a b x hs).trans (switch_skein a b x).symm
  rw [ih] at e
  exact sub_left_inj.mp e

end GaussFormula
