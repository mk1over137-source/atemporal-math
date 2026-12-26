/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import GaussSkein
import Mathlib.Algebra.Polynomial.Coeff

/-! # The quadratic coefficient of a formal Conway system

No Conway polynomial of a knot is defined here. The structure `Conway` is a list
of axioms for polynomials attached to formal lists of arrows. `GaussRealization`
satisfies them with a quadratic polynomial. The coefficient theorems restate
the results on the signed two-arrow sum for every such system.

The inputs here are polynomial skein relations, not a formula for any
coefficient. First the knot constant term is determined by switching
until descending. Then switches between the components of a smoothing
give its linear coefficient. Finally these computations determine the
quadratic coefficient for the original list of arrows.
-/

namespace GaussFormula

open Polynomial

variable {α : Type*} [LinearOrder α]
variable {S : List (Arrow α) → Prop} {K : List (Arrow α) → ℤ[X]}
  {L : Arrow α → List (Arrow α) → ℤ[X]}

/-- A normalized Conway system on an admissible family of knot diagrams.
K is the knot polynomial and L x the polynomial after oriented smoothing
of x. A mixed smoothing joins the two components into a knot. -/
structure Conway (S : List (Arrow α) → Prop) (K : List (Arrow α) → ℤ[X])
    (L : Arrow α → List (Arrow α) → ℤ[X]) : Prop where
  /-- Admissibility is independent of crossing enumeration. -/
  perm : ∀ {d e}, S d → d.Perm e → S e
  /-- Admissibility is preserved by switching a crossing. -/
  close : ∀ a b x, S (a ++ x :: b) → S (a ++ switched x :: b)
  /-- A descending diagram represents the unknot. -/
  descending : ∀ d, S d → Descending d → K d = 1
  /-- Oriented skein relation with one-component input. -/
  knot : ∀ a b x, S (a ++ x :: b) →
    K (a ++ x :: b) - K (a ++ switched x :: b) = C x.sign * (X * L x (a ++ b))
  /-- When the first component always passes under the second, the link splits. -/
  split : ∀ x d, S (x :: d) → (∀ y ∈ d, ¬straddles x y) → L x d = 0
  /-- Oriented skein relation at a crossing between the two smoothed components. -/
  mixed : ∀ x a b y, S (x :: (a ++ y :: b)) → straddles x y → ∃ d, S d ∧
    L x (a ++ y :: b) - L x (a ++ switched y :: b) = C y.sign * (X * K d)

theorem knot_constant (h : Conway S K L) {d} (hd : S d) : (K d).coeff 0 = 1 := by
  refine switch_induction (P := fun e => (K e).coeff 0 = 1)
    (good := fun x => x.over ≤ x.under) (fun _ hx => le_of_not_ge hx)
    (fun a b x hs _ => h.close a b x hs) ?_ ?_ hd
  · intro e he hg
    rw [h.descending e he hg,coeff_one]
    rfl
  intro a b x hs _ ih
  have eq := congrArg (fun p : ℤ[X] => p.coeff 0) (h.knot a b x hs)
  simp only [coeff_sub,coeff_C_mul,coeff_X_mul_zero,mul_zero,sub_eq_zero] at eq
  exact eq.trans ih

open scoped Classical

private theorem smooth_change {x y : Arrow α} (a b : List (Arrow α))
    (hy : straddles x y) :
    smoothing x (a ++ y :: b) - smoothing x (a ++ switched y :: b) = y.sign := by
  simp [smoothing,linkTerm,hy,component_swap hy]

/-- Directed linking is forced by the mixed skein relation and split normalization. -/
theorem link_linear (h : Conway S K L) {d} {x} (hd : S (x :: d)) :
    (L x d).coeff 1 = smoothing x d := by
  refine switch_induction (S := fun e => S (x :: e))
    (P := fun e => (L x e).coeff 1 = smoothing x e)
    (good := fun y => ¬straddles x y)
    (fun _ hy => component_swap (of_not_not hy))
    (fun a b y hs _ => h.close (x :: a) b y hs) ?_ ?_ hd
  · intro e he hg
    rw [h.split x e he hg,coeff_zero,smoothing]
    refine (List.sum_eq_zero ?_).symm
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact ite_eq_right (hg y hy)
  intro a b y hs hy ih
  obtain ⟨e,he,eq⟩ := h.mixed x a b y hs (of_not_not hy)
  have ec := congrArg (fun p : ℤ[X] => p.coeff 1) eq
  simp only [coeff_sub,coeff_C_mul,coeff_X_mul,knot_constant h he,mul_one] at ec
  rw [ih] at ec
  exact sub_left_inj.mp (ec.trans (smooth_change a b (of_not_not hy)).symm)

/-- The coefficient of X² equals the based signed two-arrow sum. -/
theorem conway_coeff_two (h : Conway S K L) {d} (hd : S d) :
    (K d).coeff 2 = value d := by
  refine determined (fun e => (K e).coeff 2) h.close ?_ ?_ hd
  · intro e he hg
    rw [h.descending e he hg,coeff_one]
    rfl
  intro a b x hs
  have eq := congrArg (fun p : ℤ[X] => p.coeff 2) (h.knot a b x hs)
  simpa only [coeff_sub,coeff_C_mul,coeff_X_mul,link_linear h (h.perm hs List.perm_middle)]
    using eq

end GaussFormula
