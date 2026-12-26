/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import GaussConway
import Mathlib.Order.Monotone.Basic

/-! # Changing traversal direction or moving the basepoint

Reversal reverses the linear order of both endpoints of every crossing.
Moving the basepoint across one visit replaces the earliest time by a
new latest time. For an underpass the exact correction is the difference
of the two directed crossing sums of the smoothed link.
-/

namespace GaussFormula

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Relabel times without changing either the overpass or the sign. -/
def relabel (f : α → β) (x : Arrow α) : Arrow β :=
  ⟨f x.under,f x.over,x.sign⟩

private theorem map_joint (f : Arrow α → Arrow β)
    (h : ∀ x y, joint (f x) (f y) = joint x y) (d : List (Arrow α)) :
    value (d.map f) = value d := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    rw [List.map_cons,value_cons,value_cons x,ih,List.map_map]
    exact congrArg (fun g => value d + (d.map g).sum) (funext (h x))

theorem increasing (f : α → β) (h : StrictMono f) (d : List (Arrow α)) :
    value (d.map (relabel f)) = value d := by
  apply map_joint
  intro x y
  simp only [joint,term,relabel,h.lt_iff_lt]

theorem reversal (f : α → β) (h : StrictAnti f) (d : List (Arrow α)) :
    value (d.map (relabel f)) = value d := by
  have he (x y : Arrow α) : term (relabel f x) (relabel f y) = term y x := by
    simp only [term,relabel,h.lt_iff_gt,mul_comm x.sign y.sign]
    grind
  exact map_joint _ (fun x y => by rw [joint,he,he,add_comm]; rfl) _

/-- Always available reversal, using the opposite order for times. -/
theorem reverse_times (d : List (Arrow α)) : value (d.map (relabel OrderDual.toDual)) = value d :=
  reversal _ (fun _ _ h => h) d

open scoped Classical

/-- The contribution of y when the interval component goes under. -/
noncomputable def underTerm (x y : Arrow α) : ℤ :=
  if straddles x (switched y) then y.sign else 0

/-- Equality of the two directed linking counts for a smoothing. -/
def Balanced (x : Arrow α) (d : List (Arrow α)) : Prop :=
  smoothing x d = (d.map (underTerm x)).sum

private theorem under_move (a b t : α) (z : ℤ) (h : a < b) (y : Arrow α)
    (h₁ : a < y.under) (h₂ : a < y.over) (h₄ : y.over < t) :
    joint ⟨a,b,z⟩ y + z * underTerm ⟨a,b,z⟩ y =
    joint ⟨t,b,z⟩ y + z * linkTerm ⟨a,b,z⟩ y := by
  simp only [joint,term,underTerm,linkTerm,straddles,switched,min_eq_left h.le,max_eq_right h.le]
  grind

/-- Exact change across an underpass, including the correction that can
occur for an abstract diagram with no planar realization. -/
theorem move_under (a b t : α) (z : ℤ) (d : List (Arrow α)) (h : a < b)
    (hmin : ∀ y ∈ d, a < y.under ∧ a < y.over) (hmax : ∀ y ∈ d, y.over < t) :
    value (⟨a,b,z⟩ :: d) - value (⟨t,b,z⟩ :: d) =
      z * (smoothing ⟨a,b,z⟩ d - (d.map (underTerm ⟨a,b,z⟩)).sum) := by
  have e := congrArg List.sum (List.map_congr_left (l := d) fun y hy =>
    under_move a b t z h y (hmin y hy).1 (hmin y hy).2 (hmax y hy))
  simp only [List.sum_map_add,List.sum_map_mul_left] at e
  rw [value_cons,value_cons,smoothing,mul_sub]
  omega

/-- A passage across the first overpass affects no contributing pair. -/
theorem move_over (a b t : α) (z : ℤ) (d : List (Arrow α))
    (hmin : ∀ y ∈ d, a < y.under ∧ a < y.over)
    (hmax : ∀ y ∈ d, y.under < t ∧ y.over < t) :
    value (⟨b,a,z⟩ :: d) = value (⟨b,t,z⟩ :: d) := by
  rw [value_cons,value_cons]
  congr 2
  apply List.map_congr_left
  intro y hy
  obtain ⟨_,_⟩ := hmin y hy
  obtain ⟨_,_⟩ := hmax y hy
  unfold joint term
  grind

/-- The basepoint may pass the first visit of a crossing with balanced
directed smoothing sums. The crossing can be enumerated anywhere. -/
theorem basepoint (u v : List (Arrow α)) (x : Arrow α) (t : α) (h : x.under ≠ x.over)
    (hmin : ∀ y ∈ u ++ v, min x.under x.over < y.under ∧ min x.under x.over < y.over)
    (hmax : ∀ y ∈ u ++ v, y.under < t ∧ y.over < t)
    (hb : Balanced x (u ++ v)) :
    value (u ++ x :: v) =
      value (u ++ (if x.under < x.over then {x with under := t} else {x with over := t}) :: v) := by
  rw [value_perm List.perm_middle,value_perm (List.perm_middle (l₁ := u) (l₂ := v))]
  rcases h.lt_or_gt with h|h
  · rw [ite_eq_left h]
    simp only [min_eq_left h.le] at hmin
    have eq := move_under _ _ t x.sign _ h hmin (fun y hy => (hmax y hy).2)
    rw [show smoothing x (u ++ v) = _ from hb,sub_self,mul_zero] at eq
    exact sub_eq_zero.mp eq
  rw [ite_eq_right (not_lt.mpr h.le)]
  simp only [min_eq_right h.le] at hmin
  exact move_over _ _ _ _ _ hmin hmax

open Polynomial

variable {S : List (Arrow α) → Prop} {K : List (Arrow α) → ℤ[X]}
  {L : Arrow α → List (Arrow α) → ℤ[X]}

/-- Split normalization when the interval component is always above.
Together with the opposite normalization in Conway this suffices for
the directed balance identity. -/
def SplitAbove (S : List (Arrow α) → Prop)
    (L : Arrow α → List (Arrow α) → ℤ[X]) : Prop :=
  ∀ x d, S (x :: d) → (∀ y ∈ d, ¬straddles x (switched y)) → L x d = 0

theorem directed_balance (h : Conway S K L) (hs : SplitAbove S L)
    {x d} (hd : S (x :: d)) : Balanced x d := by
  unfold Balanced
  rw [← link_linear h hd]
  refine switch_induction (S := fun e => S (x :: e))
    (P := fun e => (L x e).coeff 1 = (e.map (underTerm x)).sum)
    (good := fun y => ¬straddles x (switched y))
    (fun _ hy => component_swap (of_not_not hy))
    (fun a b y he _ => h.close (x :: a) b y he) ?_ ?_ hd
  · intro e he hg
    rw [hs x e he hg,coeff_zero]
    refine (List.sum_eq_zero ?_).symm
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact ite_eq_right (hg y hy)
  intro a b y he hy ih
  have hi : straddles x (switched y) := of_not_not hy
  obtain ⟨e,he',eq⟩ := h.mixed x a b (switched y) (h.close (x :: a) b y he) hi
  have ec := congrArg (fun p : ℤ[X] => p.coeff 1) eq
  simp only [coeff_sub,switched_twice,coeff_C_mul,coeff_X_mul,knot_constant h he',mul_one] at ec
  rw [ih,show (switched y).sign = -y.sign from rfl] at ec
  have t : underTerm x (switched y) = 0 := ite_eq_right (component_swap hi)
  have u : underTerm x y = y.sign := ite_eq_left hi
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,t,u] at ec ⊢
  omega

/-- Moving the basepoint preserves the sum on normalized classical
systems, without taking a linking equality as a further hypothesis. -/
theorem conway_basepoint (h : Conway S K L) (hs : SplitAbove S L)
    (u v : List (Arrow α)) (x : Arrow α) (t : α) (hd : S (u ++ x :: v))
    (he : x.under ≠ x.over)
    (hmin : ∀ y ∈ u ++ v, min x.under x.over < y.under ∧ min x.under x.over < y.over)
    (hmax : ∀ y ∈ u ++ v, y.under < t ∧ y.over < t) :
    value (u ++ x :: v) =
      value (u ++ (if x.under < x.over then {x with under := t} else {x with over := t}) :: v) :=
  basepoint u v x t he hmin hmax (directed_balance h hs (h.perm hd List.perm_middle))

end GaussFormula
