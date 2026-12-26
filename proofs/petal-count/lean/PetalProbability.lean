/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalCount
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-! # Reduction of the associated arc presentation

The binding vertices are the strand heights. Page i joins strand i to the
next strand in the traversal. In the star presentation page i+2 follows
page i around the binding. Both the page and the vertex versions of a
generalized destabilization are allowed. See Dynnikov, *Arc-presentations
of links*, §1.6. This module works with the discrete presentation.
-/

namespace PetalArc

open Finset PetalCyclic

variable {m : ℕ} {S : Finset (Fin (m+1))} {a b x y : Fin (m+1)}

/-- Consecutive points in the oriented traversal of the surviving labels. -/
def Next (S : Finset (Fin (m+1))) (x y : Fin (m+1)) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ∀ z ∈ S, ¬ turn x.val z.val y.val

/-- Page order of the star, going two steps forward in traversal order. -/
def Star (S : Finset (Fin (m+1))) (x y : Fin (m+1)) : Prop :=
  ∃ z, Next S x z ∧ Next S z y

/-- The page order induced by removing a single page. -/
def bypass {α : Type*} (P : α → α → Prop) (x u v : α) : Prop :=
  P u v ∨ (P u x ∧ P x v)

/-- A certificate consists solely of generalized destabilizations ending
at the two-page presentation. The one-point word represents the base case. -/
inductive Simple (r : Fin (m+1) → ℕ) :
    Finset (Fin (m+1)) → (Fin (m+1) → Fin (m+1) → Prop) → Prop
  | base {T : Finset (Fin (m+1))} {P} (h : T.card = 1 ∨ T.card = 2) : Simple r T P
  | vertex {T : Finset (Fin (m+1))} {P i j} (sz : 3 ≤ T.card)
      (h : Next T i j) (adj : Neighbours r T i j)
      (tail : Simple r (T.erase i) (bypass P i)) : Simple r T P
  | page {T : Finset (Fin (m+1))} {P : Fin (m+1) → Fin (m+1) → Prop} {i j}
      (sz : 3 ≤ T.card) (h : Next T j i) (adj : P j i)
      (tail : Simple r (T.erase i) (bypass P i)) : Simple r T P

theorem pred_unique (h : Next S x a) (g : Next S y a) : x = y := by
  have hu := h.2.2.2 _ g.1
  have hv := g.2.2.2 _ h.1
  have hx := h.2.2.1
  have hy := g.2.2.1
  unfold turn at *
  omega

theorem pred_exists (h : Next S a b) : ∃ p, Next S p a := by
  have hn : (S.erase a).Nonempty := ⟨b, mem_erase.mpr ⟨h.2.2.1.symm,h.2.1⟩⟩
  obtain ⟨p,hp,hmax⟩ := exists_max_image (S.erase a) (fun i => i-a) hn
  obtain ⟨hne,hm⟩ := mem_erase.mp hp
  refine ⟨p,hm,h.1,hne,fun z hz ht => ?_⟩
  have hza : z ≠ a := by rintro rfl; unfold turn at ht; omega
  rw [rotate, rotate, turn_iff_sub hne hza] at ht
  exact (not_lt_of_ge (hmax z (mem_erase.mpr ⟨hza,hz⟩))) ht

private theorem lift_next (h : Next S a b) (g : Next (cut S a b) x y) :
    Next S x y ∨ (Next S x a ∧ Next S b y) := by
  obtain ⟨hx,hxa,hxb⟩ := mem_cut.mp g.1
  obtain ⟨hy,hya,hyb⟩ := mem_cut.mp g.2.1
  obtain ⟨ha,hb,hab,ex⟩ := h
  have hxy := g.2.2.1
  have p := ex x hx
  have q := ex y hy
  by_cases u : turn x.val a.val y.val
  · right
    have v : turn x.val b.val y.val := by unfold turn at *; omega
    refine ⟨⟨hx,ha,hxa,?_⟩,⟨hb,hy,hyb.symm,?_⟩⟩
    · intro z hz ht
      have hn : z ∈ cut S a b := by
        rw [mem_cut]
        exact ⟨hz,by unfold turn at *; omega,by unfold turn at *; omega⟩
      exact g.2.2.2 z hn (by unfold turn at *; omega)
    · intro z hz ht
      have hn : z ∈ cut S a b := by
        rw [mem_cut]
        exact ⟨hz,by unfold turn at *; omega,by unfold turn at *; omega⟩
      exact g.2.2.2 z hn (by unfold turn at *; omega)
  · left
    refine ⟨hx,hy,hxy,fun z hz ht => ?_⟩
    exact g.2.2.2 z (mem_cut.mpr
      ⟨hz,by unfold turn at *; omega,by unfold turn at *; omega⟩) ht

private theorem star_cut {P : Fin (m+1) → Fin (m+1) → Prop} (h : Next S a b)
    (hp : ∀ i j, Star S i j → P i j) (st : Star (cut S a b) x y) :
    bypass (bypass P a) b x y := by
  obtain ⟨z,hx,hy⟩ := st
  rcases lift_next h hx with u|⟨u,u'⟩ <;> rcases lift_next h hy with v|⟨v,v'⟩
  · exact .inl (.inl (hp x y ⟨z,u,v⟩))
  · exact .inl (.inr ⟨hp x a ⟨z,u,v⟩, hp a y ⟨b,h,v'⟩⟩)
  · exact .inr ⟨.inl (hp x b ⟨a,u,h⟩), .inl (hp b y ⟨z,u',v⟩)⟩
  · exact (hx.2.2.1 (pred_unique u v)).elim

theorem next_survives {p : Fin (m+1)} (h : Next S a b) (u : Next S p a)
    (hs : 3 ≤ S.card) : Next (S.erase a) p b := by
  have hpb : p ≠ b := by
    rintro rfl
    have hl : S ⊆ {a,p} := by
      intro x hx
      have h₁ := h.2.2.2 x hx
      have h₂ := u.2.2.2 x hx
      have := h.2.2.1
      simp only [mem_insert, mem_singleton]
      unfold turn at *
      omega
    have hm := (card_le_card hl).trans (card_insert_le _ _)
    rw [card_singleton] at hm
    omega
  refine ⟨mem_erase.mpr ⟨u.2.2.1,u.1⟩,mem_erase.mpr ⟨h.2.2.1.symm,h.2.1⟩,
    hpb,fun z hz ht => ?_⟩
  obtain ⟨hz,hm⟩ := mem_erase.mp hz
  have h₁ := h.2.2.2 z hm
  have h₂ := u.2.2.2 z hm
  have h₃ := h.2.2.2 p u.1
  have ha := u.2.2.1
  have hb := h.2.2.1
  unfold turn at *
  omega

private theorem orient (w : Equiv.Perm (Fin (m+1))) (h : Legal (ranks w) S a b) :
    Next S a b ∨ Next S b a := by
  have e := (neighbours_iff (ranks_injective w false) S h.2.2.1).mp (h.2.2.2 false)
  rcases e with e|e
  · refine .inl ⟨h.1,h.2.1,h.2.2.1,fun z hz ht => ?_⟩
    exact e z (mem_cut.mpr ⟨hz,by unfold turn at ht; omega,by unfold turn at ht; omega⟩) ht
  · refine .inr ⟨h.2.1,h.1,h.2.2.1.symm,fun z hz ht => ?_⟩
    exact e z (mem_cut.mpr ⟨hz,by unfold turn at ht; omega,by unfold turn at ht; omega⟩) ht

/-- An odd star diagram admitting the deletion sequence has a discrete
simplification certificate on its binding vertices and pages. -/
theorem simplify (w : Equiv.Perm (Fin (m+1))) {n : ℕ}
    (hw : Wins (ranks w) S n) {P : Fin (m+1) → Fin (m+1) → Prop}
    (hp : ∀ i j, Star S i j → P i j) : Simple (ranks w true) S P := by
  induction n generalizing S P with
  | zero => exact .base (.inl (wins_size hw))
  | succ n ih =>
    have hc := wins_size hw
    have step {i j} (h : Legal (ranks w) S i j) (o : Next S i j)
        (u : Wins (ranks w) (cut S i j) n) : Simple (ranks w true) S P := by
      refine .vertex (by omega) o (h.2.2.2 true) ?_
      have hs := card_erase_of_mem h.1
      by_cases hz : n = 0
      · exact .base (.inr (by omega))
      obtain ⟨p,v⟩ := pred_exists o
      refine .page (by omega) (next_survives o v (by omega)) (.inl (hp p j ⟨i,v,o⟩)) ?_
      exact ih u (fun _ _ => star_cut o hp)
    rw [Wins] at hw
    obtain ⟨i,j,h,u⟩ := hw
    rcases orient w h with o|o
    · exact step h o u
    · rw [cut_comm] at u
      exact step (legal_symm h) o u

/-- The finite event of admitting a generalized destabilization sequence. -/
def Certified (w : Equiv.Perm (Fin (m+1))) : Prop :=
  Simple (ranks w true) univ (Star univ)

theorem certificate {w : Equiv.Perm (Fin (m+1))} (h : Cancellable w) :
    Certified w := simplify w h (fun _ _ e => e)

/-- Probability under the uniform distribution of labelled permutations. -/
noncomputable def probability (N : ℕ) (A : Equiv.Perm (Fin N) → Prop) : ℝ := by
  classical
  exact (#{w | A w} : ℝ) / Fintype.card (Equiv.Perm (Fin N))

/-- A uniform lower bound for every event containing the certified diagrams. -/
theorem probability_lower (m : ℕ) (A : Equiv.Perm (Fin (m+1)) → Prop)
    (ha : ∀ w, Certified w → A w) : (F (m+1) : ℝ) / (m+1).factorial ≤ probability (m+1) A := by
  classical
  unfold probability
  rw [Fintype.card_perm, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  unfold F
  apply card_le_card
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,ha w (certificate (mem_filter.mp hw).2)⟩

theorem certified_probability (n : ℕ) :
    (F (2*n+1) : ℝ) / (2*n+1).factorial ≤ probability (2*n+1) Certified :=
  probability_lower _ _ (fun _ h => h)

/-- Application to a knot model once the two-page presentation represents
the unknot and the diagram moves are known to preserve the represented knot. -/
theorem unknot_lower {K : Type*} (n : ℕ) (knot : Equiv.Perm (Fin (2*n+1)) → K)
    (unknot : K) (sound : ∀ w, Certified w → knot w = unknot) :
    (F (2*n+1) : ℝ) / (2*n+1).factorial ≤ probability (2*n+1) (fun w => knot w = unknot) :=
  probability_lower _ _ sound

end PetalArc
