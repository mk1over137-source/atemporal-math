/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import EightTrialsEuclid

/-! # Oriented integer crossings for polygonal paths

Each route is read with a sign for every traversal of a piece. The
evaluation functional sums over that oriented list. It respects the
mod-two count, while intermediate endpoints cancel over the integers.
-/

open LinkParity TriangleRank

namespace EightTrials

/-- A finite signed sum of evaluations acts on integer weights of pieces. -/
abbrev Eval := (Piece → ℤ) →+ ℤ

/-- A signed traversal of a list, in the same sense as LinkParity.Joins.
Whole-path reversal negates all coefficients. -/
inductive Orients : List Piece → Vertex → Vertex → Eval → Prop
  | nil (a : Vertex) : Orients [] a a 0
  | left (e : Piece) {es : List Piece} {b : Vertex} {T : Eval}
      (h : Orients es (e.atX e.r) b T) :
      Orients (e :: es) (e.atX e.l) b (Pi.evalAddMonoidHom _ e + T)
  | right (e : Piece) {es : List Piece} {b : Vertex} {T : Eval}
      (h : Orients es (e.atX e.l) b T) :
      Orients (e :: es) (e.atX e.r) b (T - Pi.evalAddMonoidHom _ e)
  | reverse {es : List Piece} {a b : Vertex} {T : Eval}
      (h : Orients es a b T) : Orients es b a (-T)

variable {es fs : List Piece} {a b c d : Vertex} {T U : Eval}

private theorem orient (h : Joins es a b) : ∃ T, Orients es a b T := by
  induction h with
  | nil a => exact ⟨_,.nil _⟩
  | left e _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.left e h⟩
  | right e _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.right e h⟩
  | reverse _ ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.reverse h⟩

private theorem evaluate_endpoints (h : Orients es a b T) (F : Vertex → ℤ) :
    T (fun e => F (e.atX e.l) - F (e.atX e.r)) = F a - F b := by
  induction h with
  | nil => simp
  | reverse _ ih => rw [AddMonoidHom.neg_apply,ih,neg_sub]
  | left e _ ih => simp [ih]
  | right e _ ih => simp [ih]

private theorem evaluate_mod (h : Orients es a b T) (F : Piece → ℤ) :
    (T F : ZMod 2) = (es.map fun e => (F e : ZMod 2)).sum := by
  induction h with
  | nil => simp
  | reverse _ ih => simp [ih,ZMod.neg_eq_self_mod_two]
  | left e _ ih => simp [ih]
  | right e _ ih => simp [ih,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]

private theorem evaluate_congr (h : Orients es a b T) {F G : Piece → ℤ}
    (hfg : ∀ e ∈ es, F e = G e) : T F = T G := by
  induction h with
  | nil => simp
  | reverse _ ih => simp [ih hfg]
  | left e _ ih | right e _ ih =>
    simp [ih (fun u hu => hfg u (List.mem_cons_of_mem _ hu)),hfg e List.mem_cons_self]

private theorem evaluate_comm (h : Orients es a b T) (U : Eval) (F : Piece → Piece → ℤ) :
    T (fun e => U (F e)) = U (fun f => T (fun e => F e f)) := by
  induction h with
  | nil => exact (map_zero U).symm
  | reverse _ ih =>
    simp only [AddMonoidHom.neg_apply,ih]
    exact (map_neg U _).symm
  | left e _ ih =>
    simp only [AddMonoidHom.add_apply,Pi.evalAddMonoidHom_apply,ih]
    exact (map_add U _ _).symm
  | right e _ ih =>
    simp only [AddMonoidHom.sub_apply,Pi.evalAddMonoidHom_apply,ih]
    exact (map_sub U _ _).symm

private theorem path_mod (h : Orients es a b T) (k : Orients fs c d U) :
    (T (fun e => U (signedOver e)) : ZMod 2) = crossings es fs := by
  simp only [evaluate_mod h,evaluate_mod k,signed_mod,crossings]

private theorem inner_endpoints (k : Orients fs c d U) (e : Piece)
    (hr : ∀ f ∈ fs, e.Regular f) :
    U (signedOver e) - U (fun f => signedOver f e) =
      abovePoint e c - abovePoint e d +
        (U (fun f => belowPoint f (e.atX e.l)) - U (fun f => belowPoint f (e.atX e.r))) := by
  rw [← map_sub,← evaluate_endpoints k (abovePoint e),← map_sub,← map_add]
  exact evaluate_congr k (fun f hf => end_diff _ _ (hr f hf))

private theorem path_endpoints (h : Orients es a b T) (k : Orients fs c d U)
    (hr : ∀ e ∈ es, ∀ f ∈ fs, e.Regular f) :
    T (fun e => U (signedOver e)) - U (fun f => T (signedOver f)) =
      T (fun e => abovePoint e c) - T (fun e => abovePoint e d) +
        (U (fun f => belowPoint f a) - U (fun f => belowPoint f b)) := by
  let G (v : Vertex) := U (fun f => belowPoint f v)
  rw [evaluate_comm k T signedOver,← map_sub]
  change _ = _ + (G a - G b)
  rw [← evaluate_endpoints h G,← map_sub,← map_add]
  exact evaluate_congr h (fun e he => inner_endpoints k _ (hr e he))

variable {n : ℕ}

/-- Compatible chain orientations for every directed edge, chosen once
per unordered edge. -/
structure Network (v : Fin n → Vertex) (g : Finset (Fin n) → List Piece)
    (T : Fin n → Fin n → Eval) : Prop where
  reverse : ∀ i j, T i j = -T j i
  path : ∀ i j, i ≠ j → Orients (g {i,j}) (v i) (v j) (T i j)

theorem network_exists (v : Fin n → Vertex) (g : Finset (Fin n) → List Piece)
    (hj : ∀ i j, i ≠ j → Joins (g {i,j}) (v i) (v j)) :
    ∃ T, Network v g T := by
  have exists_path (i j : Fin n) : ∃ T, i < j → Orients (g {i,j}) (v i) (v j) T := by
    by_cases h : i < j
    · obtain ⟨T,hT⟩ := orient (hj i j h.ne)
      exact ⟨T,fun _ => hT⟩
    exact ⟨0,fun ht => (h ht).elim⟩
  choose F hF using exists_path
  refine ⟨fun i j => if i < j then F i j else if j < i then -F j i else 0,?_,?_⟩
  · intro i j
    split_ifs <;> simp_all
    omega
  intro i j h
  rcases h.lt_or_gt with a|a
  · rw [ite_eq_left a]
    exact hF i j a
  rw [ite_eq_right (not_lt.mpr a.le),ite_eq_left a,Finset.pair_comm i j]
  exact .reverse (hF j i a)

/-- Signed projected crossings of two oriented polygonal edges. -/
noncomputable def pathCross (T : Fin n → Fin n → Eval) : Cross (Fin n) :=
  fun a b c d => T a b (fun e => T c d (signedOver e))

variable {v : Fin n → Vertex} {g : Finset (Fin n) → List Piece} {J : Fin n → Fin n → Eval}

theorem network_signed (h : Network v g J) :
    Signed (pathCross J) (fun T U => crossings (g T) (g U)) := by
  constructor
  · intro a b c d
    unfold pathCross
    rw [h.reverse a b, AddMonoidHom.neg_apply]
  · intro a b c d
    unfold pathCross
    rw [h.reverse c d]
    exact map_neg (J a b) _
  · intro a b c d hn
    simp at hn
    exact path_mod (h.path a b hn.1.1) (h.path c d hn.2.2)

theorem network_reciprocal (h : Network v g J)
    (hr : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l}, e.Regular f) :
    Reciprocal (pathCross J) := by
  apply reciprocal
  refine ⟨fun i j k => J i j (fun e => abovePoint e (v k)),
    fun i j k => J i j (fun e => belowPoint e (v k)),?_⟩
  intro i j k l hn
  exact path_endpoints (h.path i j (by simp at hn; grind)) (h.path k l (by simp at hn; grind))
    (hr i j k l hn)

/-- All inputs to the uniform eight-vertex estimates for a polygonal
network in a regular projection. -/
theorem polygon_input (v : Fin n → Vertex) (g : Finset (Fin n) → List Piece)
    (hx : Function.Injective (fun i => (v i).x))
    (hj : ∀ i j, i ≠ j → Joins (g {i,j}) (v i) (v j))
    (hr : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l}, e.Regular f) :
    ∃ J D W, Network v g J ∧
      Diagram D W (fun T U => crossings (g T) (g U)) ∧
      Signed (pathCross J) (fun T U => crossings (g T) (g U)) ∧ Reciprocal (pathCross J) := by
  obtain ⟨J,h⟩ := network_exists v g hj
  exact ⟨J,_,_,h,projected_diagram v g hx hj hr,network_signed h,network_reciprocal h hr⟩

end EightTrials
