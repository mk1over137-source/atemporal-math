/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import GaussMoves

/-! # The third Reidemeister move for the two-arrow sum

The three time intervals are on the top, middle and bottom strands.
Their visits are labelled by the other strand, rather than sorted by time.
The local move interchanges the two visits on every strand, leaving the
crossing signs fixed. Only the sign consistency for the two crossings
with the lower strand is needed.
-/

namespace GaussFormula

variable {α : Type*}

/-- Two distinct visits on one strand. -/
structure Track (α : Type*) where
  /-- Visit to the higher of the other two strands. -/
  a : α
  /-- Visit to the lower of the other two strands. -/
  b : α
  /-- The two visits do not coincide. -/
  ne : a ≠ b

/-- Exchange the order of the two visits for a triangle move. -/
def exchanged (p : Track α) : Track α := ⟨p.b,p.a,p.ne.symm⟩

/-- Top strand over middle. -/
def upper (p q : Track α) (s : ℤ) : Arrow α := ⟨q.a,p.a,s⟩

/-- Top strand over bottom. -/
def long (p r : Track α) (s : ℤ) : Arrow α := ⟨r.a,p.b,s⟩

/-- Middle strand over bottom. -/
def lower (q r : Track α) (s : ℤ) : Arrow α := ⟨r.b,q.b,s⟩

variable [LinearOrder α]

/-- Both visits in the first strand occur before both in the second. -/
def Before (p q : Track α) : Prop :=
  p.a < q.a ∧ p.a < q.b ∧ p.b < q.a ∧ p.b < q.b

/-- The two strand intervals do not overlap. -/
def Separate (p q : Track α) : Prop := Before p q ∨ Before q p

/-- Adjust the crossing sign by the local direction along the strand. -/
def adjusted (p : Track α) (s : ℤ) : ℤ := if p.a < p.b then s else -s

private theorem upper_first (p q r : Track α) (s t u : ℤ) (h : adjusted p t = adjusted q u)
    (hpq : Separate p q) (hpr : Separate p r) :
    term (upper p q s) (long p r t) + term (upper p q s) (lower q r u) =
    term (upper (exchanged p) (exchanged q) s) (long (exchanged p) (exchanged r) t) +
      term (upper (exchanged p) (exchanged q) s) (lower (exchanged q) (exchanged r) u) := by
  have h₁ := p.ne
  have h₂ := q.ne
  unfold adjusted at h
  unfold Separate Before at hpq hpr
  simp only [term,upper,long,lower,exchanged]
  grind

private theorem upper_last (p q r : Track α) (s t u : ℤ) (h : adjusted p t = adjusted q u)
    (hpq : Separate p q) (hpr : Separate p r) :
    term (long p r t) (upper p q s) + term (lower q r u) (upper p q s) =
    term (long (exchanged p) (exchanged r) t) (upper (exchanged p) (exchanged q) s) +
      term (lower (exchanged q) (exchanged r) u) (upper (exchanged p) (exchanged q) s) := by
  have h₁ := p.ne
  have h₂ := q.ne
  unfold adjusted at h
  unfold Separate Before at hpq hpr
  simp only [term,upper,long,lower,exchanged]
  grind

private theorem lower_pair (p q r : Track α) (t u : ℤ)
    (hpr : Separate p r) (hqr : Separate q r) :
    joint (long p r t) (lower q r u) = 0 := by
  unfold Separate Before at *
  apply under_neighbors <;> simp only [Outside,long,lower] <;> grind

private theorem swap_clear {p : Track α} {d : List (Arrow α)}
    (h : Clear p.a p.b d) : Clear p.b p.a d := by
  intro y hy
  have he := h y hy
  unfold Outside at *
  grind

/-- The triangle move. Each strand contains only its own two visits.
The order of the three disjoint strands along the knot is arbitrary. -/
theorem move_three (p q r : Track α) (s t u : ℤ) (d : List (Arrow α))
    (h : adjusted p t = adjusted q u)
    (hpq : Separate p q) (hpr : Separate p r) (hqr : Separate q r)
    (hp : Clear p.a p.b d) (hq : Clear q.a q.b d) (hr : Clear r.a r.b d) :
    value (upper p q s :: long p r t :: lower q r u :: d) =
    value (upper (exchanged p) (exchanged q) s :: long (exchanged p) (exchanged r) t ::
      lower (exchanged q) (exchanged r) u :: d) := by
  have e₁ := external (upper p q s) (upper (exchanged p) (exchanged q) s) d rfl hq hp
  have e₂ := external (long p r t) (long (exchanged p) (exchanged r) t) d rfl hr (swap_clear hp)
  have e₃ := external (lower q r u) (lower (exchanged q) (exchanged r) u) d rfl
    (swap_clear hr) (swap_clear hq)
  have sep {i j : Track α} (h : Separate i j) : Separate (exchanged i) (exchanged j) := by
    simp only [Separate,Before,exchanged] at *
    grind
  simp only [value_cons,List.map_cons,List.sum_cons,e₁,e₂,e₃,lower_pair p q r t u hpr hqr,
    lower_pair _ _ _ t u (sep hpr) (sep hqr)]
  have ha := upper_first p q r s t u h hpq hpr
  have hb := upper_last p q r s t u h hpq hpr
  unfold joint
  omega

end GaussFormula
