/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import EightTrialsDiagram
import Mathlib.Tactic.Abel

/-! # Oriented face differences and actual exchange cycles

An integer edge-pair table is extended bilinearly to directed cycles.
The six endpoint choices are represented by even permutations, so their
exchange cycles are precisely differences of oriented boundary faces.
-/

namespace EightTrials

variable {α G : Type*} [AddCommGroup G]

/-- Exchange of the two internal vertices of a directed path, evaluated
on an arbitrary table of directed-edge coefficients. -/
def cycle (A : α → α → G) (x : Fin 4 → α) : G :=
  A (x 0) (x 1) + A (x 1) (x 2) + A (x 2) (x 3) -
    (A (x 0) (x 2) + A (x 2) (x 1) + A (x 1) (x 3))

private def tri (A : α → α → G) (a b c : α) : G := A b c - A a c + A a b

private def facet (A : α → α → G) (x : Fin 4 → α) : Fin 4 → G :=
  ![tri A (x 1) (x 2) (x 3), -tri A (x 0) (x 2) (x 3),
    tri A (x 0) (x 1) (x 3), -tri A (x 0) (x 1) (x 2)]

/-- Six even orders with the prescribed first and last entries. -/
def order : Fin 6 → Fin 4 → Fin 4 :=
  ![![0,2,3,1], ![0,3,1,2], ![0,1,2,3], ![1,0,3,2], ![1,2,0,3], ![2,0,1,3]]

private theorem boundary (A : α → α → G) (x : Fin 4 → α) :
    ∑ i, facet A x i = 0 := by
  rw [Fin.sum_univ_four]
  simp [facet,tri]
  abel

private theorem faces_cycle (A : α → α → G) (x : Fin 4 → α)
    (neg : ∀ a b, A a b = -A b a) (i : Fin 6) :
    cycle A (x ∘ order i) = facet A x (lo i) - facet A x (hi i) := by
  have e₁ := neg (x 1) (x 0)
  have e₂ := neg (x 2) (x 0)
  have e₃ := neg (x 3) (x 0)
  have e₄ := neg (x 2) (x 1)
  have e₅ := neg (x 3) (x 1)
  have e₆ := neg (x 3) (x 2)
  fin_cases i <;> simp [cycle,order,facet,lo,hi,tri,e₁,e₂,e₃,e₄,e₅,e₆] <;> abel

private theorem facet_sub (A B : α → α → G) (x : Fin 4 → α) (i : Fin 4) :
    facet (A-B) x i = facet A x i - facet B x i := by
  fin_cases i <;> simp [facet,tri] <;> abel

private theorem facet_sum {β : Type*} (A : Fin 4 → β → β → G) (x : Fin 4 → β)
    (j : Fin 4) : ∑ i, facet (A i) x j = facet (∑ i, A i) x j := by
  fin_cases j <;> simp [facet,tri,Finset.sum_apply,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_neg_distrib]

/-- An oriented crossing table on pairs of edges. -/
abbrev Cross (α : Type*) := α → α → α → α → ℤ

open Finset TriangleRank LinkParity

/-- Reversing one strand changes its sign and reduction modulo two
counts the crossings of disjoint strands with the first strand above. -/
structure Signed [DecidableEq α] (A : Cross α) (C : Link α) : Prop where
  left : ∀ a b c d, A a b c d = -A b a c d
  right : ∀ a b c d, A a b c d = -A a b d c
  reduces : ∀ a b c d, [a,b,c,d].Nodup →
    (A a b c d : ZMod 2) = C {a,b} {c,d}

/-- Oriented link matrix of the two tetrahedral boundaries. -/
def links (A : Cross α) (x y : Fin 4 → α) : Table :=
  fun i j => facet (facet A x i) y j

theorem balanced_links (A : Cross α) (x y : Fin 4 → α) : Balanced (links A x y) := by
  constructor
  · intro i
    exact boundary _ _
  intro j
  unfold links
  rw [facet_sum,boundary]
  fin_cases j <;> simp [facet,tri]

theorem exchange_link [DecidableEq α] {A : Cross α} {C : Link α} (hs : Signed A C)
    (x y : Fin 4 → α) (i j : Fin 6) :
    cycle (cycle A (x ∘ order i)) (y ∘ order j) = difference (links A x y) i j := by
  have skew (a b : α) : A a b = -A b a := by
    funext c d
    exact hs.left a b c d
  have neg (c d : α) : cycle A (x ∘ order i) c d = -cycle A (x ∘ order i) d c := by
    simp [cycle,fun a b => hs.right a b c d]
    abel
  rw [faces_cycle _ _ neg,faces_cycle _ _ skew,facet_sub,facet_sub]
  rfl

private theorem tri_mod [DecidableEq α] {A : Cross α} {C : Link α} (hs : Signed A C)
    {a b c d x y : α} (h : [a,b,c,d,x,y].Nodup) :
    ((tri (tri A a b c) d x y : ℤ) : ZMod 2) = link C {a,b,c} {d,x,y} := by
  simp at h
  rw [expand C (by simp; grind) (by simp; grind)]
  simp only [row,tri,Pi.add_apply,Pi.neg_apply,Int.cast_add,Int.cast_neg,
    sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  rw [hs.reduces b c x y (by simp; grind),hs.reduces b c d y (by simp; grind),
    hs.reduces b c d x (by simp; grind),hs.reduces a c x y (by simp; grind),
    hs.reduces a c d y (by simp; grind),hs.reduces a c d x (by simp; grind),
    hs.reduces a b x y (by simp; grind),hs.reduces a b d y (by simp; grind),
    hs.reduces a b d x (by simp; grind)]
  ac_rfl

private theorem facet_mod (A : α → α → ℤ) (e : Fin 8 ↪ α) (s : Split) (b : Bool) (i : Fin 4) :
    ((facet A (e ∘ side s b) i : ℤ) : ZMod 2) =
      let p := face s b i
      ((tri A (e p.1) (e p.2.1) (e p.2.2) : ℤ) : ZMod 2) := by
  fin_cases i <;> simp [facet,ZMod.neg_eq_self_mod_two] <;> rfl

private theorem facet_mod_left (A : Cross α) (e : Fin 8 ↪ α) (s : Split) (i : Fin 4) (c d : α) :
    (facet A (e ∘ side s false) i c d : ZMod 2) =
      let p := face s false i
      (tri A (e p.1) (e p.2.1) (e p.2.2) c d : ZMod 2) := by
  have eq : facet A (e ∘ side s false) i c d =
      facet (fun a b => A a b c d) (e ∘ side s false) i := by fin_cases i <;> rfl
  rw [eq]
  exact facet_mod _ _ _ _ _

variable {n : ℕ} {A : Cross (Fin n)} {C : Link (Fin n)}

/-- All split tables on the given sample. -/
def tables (A : Cross (Fin n)) (e : Fin 8 ↪ Fin n) (s : Split) :=
  links A (e ∘ side s false) (e ∘ side s true)

private theorem agreement_mod (hs : Signed A C) (e : Fin 8 ↪ Fin n) (c : Cell) :
    (tables A e c.1 c.2.1 c.2.2 : ZMod 2) = bit C e (triangles c) := by
  have h := tri_mod hs ((distinct_faces c).map e.injective)
  unfold tables links
  rw [facet_mod]
  dsimp only
  rw [tri,Int.cast_add,Int.cast_sub,facet_mod_left,facet_mod_left,facet_mod_left]
  rw [← Int.cast_sub,← Int.cast_add]
  exact h

theorem table_agrees (hs : Signed A C) (e : Fin 8 ↪ Fin n) : Agrees C e (tables A e) := by
  intro c
  rw [← agreement_mod hs, ne_eq, CharP.intCast_eq_zero_iff (ZMod 2) 2, Int.dvd_iff_emod_eq_zero]
  norm_num

private def localOrder (i j : Fin 6) (k : Fin 8) : Fin 8 :=
  if h : k.val < 4 then ⟨(order i ⟨k.val,h⟩).val,by omega⟩
  else ⟨(order j ⟨k.val-4,by omega⟩).val + 4,by omega⟩

private theorem local_injective (i j : Fin 6) : Function.Injective (localOrder i j) := by
  have h : ∀ u v a b, localOrder u v a = localOrder u v b → a = b := by decide +kernel
  exact fun _ _ e => h i j _ _ e

/-- Reorder only the selected eight positions for a given face choice. -/
noncomputable def rearrange (d : Choice) : Equiv.Perm (Fin 8) :=
  let f := arrangementLabel d.1 ∘ localOrder d.2.1 d.2.2
  have hi : Function.Injective f := (arrangement_injective _).comp (local_injective _ _)
  Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩

/-- Signed exchange link of consecutive first and second quadruples. -/
def exchange (A : Cross (Fin n)) (e : Fin 8 ↪ Fin n) : ℤ :=
  cycle (cycle A (fun i => e ⟨i.val,by omega⟩)) (fun j => e ⟨j.val+4,by omega⟩)

private theorem ordered_value (hs : Signed A C) (e : Fin 8 ↪ Fin n) (d : Choice) :
    exchange A ((rearrange d).toEmbedding.trans e) =
      difference (tables A e d.1) d.2.1 d.2.2 := by
  let w := (rearrange d).toEmbedding.trans e
  have left : (fun i : Fin 4 => w ⟨i.val,by omega⟩) =
      (e ∘ side d.1 false) ∘ order d.2.1 := by
    funext i
    fin_cases i <;> rfl
  have right : (fun i : Fin 4 => w ⟨i.val+4,by omega⟩) =
      (e ∘ side d.1 true) ∘ order d.2.2 := by
    funext i
    fin_cases i <;> rfl
  unfold exchange
  rw [left,right]
  exact exchange_link hs _ _ _ _

variable {D : Fin n → Fin n → ZMod 2} {W : Finset (Fin n) → Fin n → ZMod 2}

/-- The local 10/63 bound after summing all 35 × 6 × 6 choices. -/
theorem local_count (hd : Diagram D W C) (hs : Signed A C) (e : Fin 8 ↪ Fin n) :
    200 ≤ #{d : Choice | exchange A ((rearrange d).toEmbedding.trans e) ≠ 0} := by
  have h := incidence hd (table_agrees hs e) (fun _ => balanced_links _ _ _)
  simp only [card_filter,Fintype.sum_prod_type,ordered_value hs,ne_eq,ite_not]
  exact two_hundred common_neighbors h

/-- Conditional 10/63 success for paired blocks in an actual uniform tour. -/
theorem signed_trials (hd : Diagram D W C) (hs : Signed A C) :
    FiniteAtoms.Trials (count (fun e => decide (exchange A e ≠ 0))) (n/8) FiniteAtoms.rate := by
  apply of_incidence common_neighbors rearrange
  intro e
  refine ⟨tables A e,incidence hd (table_agrees hs e) (fun _ => balanced_links _ _ _),?_⟩
  intro d
  rw [decide_eq_true_eq,ordered_value hs]

/-- Uniform ordered samples on the given eight labels, directly counting
the successful orderings out of all 40320 permutations. -/
theorem facebound (hd : Diagram D W C) (hs : Signed A C) (e : Fin 8 ↪ Fin n) :
    6400 ≤ #{σ : Equiv.Perm (Fin 8) | exchange A (σ.toEmbedding.trans e) ≠ 0} := by
  have hf (σ : Equiv.Perm (Fin 8)) :
      FiniteAtoms.rate.val * Fintype.card Choice ≤
      (#{d : Choice | exchange A ((Equiv.mulRight (rearrange d) σ).toEmbedding.trans e) ≠ 0} :
        ℝ) := by
    have hrate : FiniteAtoms.rate.val * Fintype.card Choice = 200 := by
      norm_num [FiniteAtoms.rate,Choice,Split]
    rw [hrate]
    exact_mod_cast local_count hd hs (σ.toEmbedding.trans e)
  have ha := average (fun d => Equiv.mulRight (rearrange d)) (fun _ => True)
    (fun σ => exchange A (σ.toEmbedding.trans e) ≠ 0) (by simp) hf
  norm_num [Fintype.card_perm,Nat.factorial,FiniteAtoms.rate] at ha
  exact_mod_cast ha

end EightTrials
