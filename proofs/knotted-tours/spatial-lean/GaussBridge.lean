/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import GaussConway
import CassonGaussTour

/-! # The arrow list of a spatial tour

Each overcrossing contributes one arrow to a finite list. Its endpoints
record both the tour-edge index and the local traversal time. Regrouping
the abstract two-arrow sum yields the concrete statistic, including all
terms with multiple visits on an edge.
-/

open CassonGauss EightTrials Equiv Finset Polynomial

namespace GaussFormula

variable {n : ℕ}

/-- Time along the based tour, breaking ties by the local order of a visit. -/
abbrev TourTime (n : ℕ) := Fin n ×ₗ EightTrials.Time

/-- Assign global encounter times to a crossing on two tour edges. -/
def locate (a b : Fin n) (x : Hit) : Arrow (TourTime n) :=
  ⟨toLex (b,x.under),toLex (a,x.over),x.weight⟩

/-- Traversals of the two edges read in the directed over-under order. -/
noncomputable def encounters (p : Fin n → Fin n → List Step) (ω : Perm (Fin n))
    (a b : Fin n) : List Hit :=
  hits (p (edge ω a).1 (edge ω a).2) (p (edge ω b).1 (edge ω b).2)

/-- Every crossing labelled by its two times on the tour. -/
noncomputable def diagram (p : Fin n → Fin n → List Step) (ω : Perm (Fin n)) :
    List (Arrow (TourTime n)) :=
  (List.ofFn fun a => (List.ofFn fun b =>
    (encounters p ω a b).map (locate a b)).flatten).flatten

private theorem sum_diagram (p : Fin n → Fin n → List Step) (ω : Perm (Fin n))
    (f : Arrow (TourTime n) → ℤ) :
    ((diagram p ω).map f).sum =
    ∑ a, ∑ b, ((encounters p ω a b).map fun x => f (locate a b x)).sum := by
  simp only [diagram,List.map_flatten,List.map_ofFn,List.sum_flatten,List.sum_ofFn,
    Function.comp_apply,List.map_map]
  rfl

private theorem sum_inside_hits (l : List Hit) (f : Hit → Fin n → ℤ) :
    (l.map fun x => ∑ i, f x i).sum = ∑ i, (l.map fun x => f x i).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,sum_add_distrib]

/-- The four labels in traversal order for crossings from a over b and c over d. -/
def visits (a b c d : Fin n) : Tuple n := ![b,c,a,d]

private def indices (n : ℕ) : Fin n × Fin n × Fin n × Fin n ≃ Tuple n where
  toFun z := visits z.1 z.2.1 z.2.2.1 z.2.2.2
  invFun i := (i 2,i 0,i 1,i 3)
  left_inv _ := rfl
  right_inv i := by funext k; fin_cases k <;> rfl

theorem visit_pair (a b c d : Fin n) (x y : Hit) :
    term (locate a b x) (locate c d y) = hitPair (visits a b c d) x y := by
  have h : interleaved (visits a b c d) x y ↔
      (locate a b x).under < (locate c d y).over ∧
      (locate c d y).over < (locate a b x).over ∧
      (locate a b x).over < (locate c d y).under := Iff.rfl
  unfold term hitPair
  split
  next he => rw [ite_eq_left (h.mpr he)]; rfl
  next he => rw [ite_eq_right (mt h.mp he)]

/-- All quadruples, including ties, are accounted for exactly. -/
theorem value_diagram (p : Fin n → Fin n → List Step) (ω : Perm (Fin n)) :
    value (diagram p ω) = gauss p ω := by
  rw [value,sum_diagram,gauss,← (indices n).sum_comp]
  simp only [sum_diagram,sum_inside_hits,visit_pair,Fintype.sum_prod_type]
  rfl

/-- The full spatial statistic is the degree-two coefficient for any
normalized Conway system admitting this diagram. -/
theorem tour_coeff {S : List (Arrow (TourTime n)) → Prop}
    {K : List (Arrow (TourTime n)) → ℤ[X]}
    {L : Arrow (TourTime n) → List (Arrow (TourTime n)) → ℤ[X]}
    (h : Conway S K L) (p : Fin n → Fin n → List Step) (ω : Perm (Fin n))
    (hd : S (diagram p ω)) :
    (K (diagram p ω)).coeff 2 = gauss p ω :=
  (conway_coeff_two h hd).trans (value_diagram p ω)

end GaussFormula
