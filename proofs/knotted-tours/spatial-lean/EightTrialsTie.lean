/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import EightTrialsOrder

/-! # Local terms of the signed two-arrow count

The two arrows run from visits 2 to 0 and from 1 to 3. The test of visit
order includes both the tour-edge index and the position on that edge.
If the edge indices are strictly increasing the order test drops out, and
the entire term factors as two signed overcrossing counts.
-/

open LinkParity

namespace EightTrials

variable {n : ℕ}

/-- Four visits in strict order along a based tour, using the local
encounter times when an edge index is repeated. -/
def interleaved (i : Fin 4 → Fin n) (x y : Hit) : Prop :=
  let t (k : Fin 4) (u : Time) : Fin n ×ₗ Time := toLex (i k,u)
  t 0 x.under < t 1 y.over ∧ t 1 y.over < t 2 x.over ∧ t 2 x.over < t 3 y.under

/-- Signed local contribution from an ordered pair of crossings. -/
noncomputable def hitPair (i : Fin 4 → Fin n) (x y : Hit) : ℤ := by
  classical
  exact if interleaved i x y then x.weight * y.weight else 0

/-- Evaluate one tuple of four edges. This covers repeated indices,
including two visits to the same side of a polygonal edge. -/
noncomputable def tie (p : Fin n → Fin n → List Step)
    (i : Fin 4 → Fin n) (e : Fin 4 → Fin n × Fin n) : ℤ :=
  let q (k : Fin 4) := p (e k).1 (e k).2
  ((hits (q 2) (q 0)).map fun x =>
    ((hits (q 1) (q 3)).map fun y => hitPair i x y).sum).sum

theorem interleaved_of_strict {i : Fin 4 → Fin n} (h : StrictMono i) (x y : Hit) :
    interleaved i x y := by
  exact ⟨Prod.Lex.toLex_lt_toLex.mpr (.inl (h (show (0 : Fin 4) < 1 by decide))),
    Prod.Lex.toLex_lt_toLex.mpr (.inl (h (show (1 : Fin 4) < 2 by decide))),
    Prod.Lex.toLex_lt_toLex.mpr (.inl (h (show (2 : Fin 4) < 3 by decide)))⟩

theorem strict_term {i : Fin 4 → Fin n} (h : StrictMono i) (p : Fin n → Fin n → List Step)
    (e : Fin 4 → Fin n × Fin n) :
    tie p i e = ((hits (p (e 2).1 (e 2).2) (p (e 0).1 (e 0).2)).map Hit.weight).sum *
      ((hits (p (e 1).1 (e 1).2) (p (e 3).1 (e 3).2)).map Hit.weight).sum := by
  simp only [tie,hitPair,interleaved_of_strict h,ite_true,List.sum_map_mul_left,
    List.sum_map_mul_right]

theorem tie_strict {v : Fin n → Vertex} {g : Finset (Fin n) → List Piece}
    {J : Fin n → Fin n → Eval} {p : Fin n → Fin n → List Step}
    (hp : Travels v g J p) {i : Fin 4 → Fin n} (h : StrictMono i) (e : Fin 4 → Fin n × Fin n) :
    tie p i e = pathCross J (e 2).1 (e 2).2 (e 0).1 (e 0).2 *
      pathCross J (e 1).1 (e 1).2 (e 3).1 (e 3).2 := by
  rw [strict_term h,path_weight hp,path_weight hp]

theorem indices_mono {i : Fin 4 → Fin n} {x y : Hit} (h : interleaved i x y) :
    Monotone i := by
  have h₀ : i 0 ≤ i 1 := (Prod.Lex.toLex_lt_toLex.mp h.1).elim le_of_lt (fun e => e.1.le)
  have h₁ : i 1 ≤ i 2 := (Prod.Lex.toLex_lt_toLex.mp h.2.1).elim le_of_lt (fun e => e.1.le)
  have h₂ : i 2 ≤ i 3 := (Prod.Lex.toLex_lt_toLex.mp h.2.2).elim le_of_lt (fun e => e.1.le)
  apply Fin.monotone_iff_le_succ.mpr
  intro a
  fin_cases a
  · exact h₀
  · exact h₁
  · exact h₂

theorem tie_nonmono {i : Fin 4 → Fin n} (h : ¬Monotone i) (p : Fin n → Fin n → List Step)
    (e : Fin 4 → Fin n × Fin n) : tie p i e = 0 := by
  have hn : ∀ x y, ¬interleaved i x y := fun _ _ hx => h (indices_mono hx)
  simp [tie,hitPair,hn]

/-- One step for a single straight directed edge. -/
noncomputable def straight (x : Fin n → PlaneNull.Point) (a b : Fin n) : List Step :=
  if h : x a 0 ≠ x b 0 then [⟨piece (x a,x b) h,decide (x a 0 < x b 0)⟩] else []

theorem straight_weight (x : Fin n → PlaneNull.Point) (a b c d : Fin n) :
    ((hits (straight x a b) (straight x c d)).map Hit.weight).sum = oriented x a b c d := by
  rw [hits_weight,oriented,straight,straight]
  by_cases h : x a 0 ≠ x b 0
  · rw [dite_eq_left h,dite_eq_left h]
    by_cases k : x c 0 ≠ x d 0
    · rw [dite_eq_left k,dite_eq_left k]
      simp only [chainSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        stepSign,decide_eq_true_eq,← mul_assoc]
      rfl
    rw [dite_eq_right k,dite_eq_right k]
    simp [chainSum]
  rw [dite_eq_right h,dite_eq_right h]
  simp [chainSum]

theorem straight_strict {i : Fin 4 → Fin n} (h : StrictMono i) (x : Fin n → PlaneNull.Point)
    (e : Fin 4 → Fin n × Fin n) :
    tie (straight x) i e = oriented x (e 2).1 (e 2).2 (e 0).1 (e 0).2 *
      oriented x (e 1).1 (e 1).2 (e 3).1 (e 3).2 := by
  rw [strict_term h,straight_weight,straight_weight]

end EightTrials
