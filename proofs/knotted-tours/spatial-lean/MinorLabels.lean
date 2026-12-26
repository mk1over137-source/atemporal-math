/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorPack

/-! # A separate reserve for every selected triangle -/

namespace ExchangeMinor

open Finset

variable {α : Type*} {r : ℕ}

/-- The sixteen labels of one row and its matching column. -/
abbrev Block (α : Type*) := Fin 4 → Fin 4 → α

/-- All labels are in the pool and no two positions have the same label. -/
structure Distinct (S : Finset α) (x : Fin r → Block α) : Prop where
  inside : ∀ i j k, x i j k ∈ S
  unique : ∀ i j k u v w, x i j k = x u v w → i = u ∧ j = v ∧ k = w

variable [DecidableEq α] {S T : Finset α} {A : Fin r → Packet α}

private theorem unique_triangle (h : Packed T A) {i u : Fin r} {j v : Fin 4} {z : α}
    (hz : z ∈ A i j) (hz' : z ∈ A u v) : i = u ∧ j = v := by
  have e : i = u := by
    by_contra ne
    exact disjoint_left.mp (h.apart ne) (part_support _ _ hz) (part_support _ _ hz')
  subst u
  exact ⟨rfl,by
    by_contra ne
    exact disjoint_left.mp ((h.valid i).disjoint ne) hz hz'⟩

private theorem fill {t : Finset α} (ht : #t = 3) (z : α) (hz : z ∉ t) :
    ∃ x : Fin 4 → α, Function.Injective x ∧ {x 0,x 1,x 2} = t ∧ x 3 = z ∧
      ∀ j, j ≠ 3 → x j ∈ t := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp ht
  simp at hz
  refine ⟨![a,b,c,z],?_,rfl,rfl,?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp at he ⊢ <;> grind
  · intro j
    fin_cases j <;> simp

theorem label (h : Packed T A) (ht : T ⊆ S) (hs : #T + 4*r ≤ #S) :
    ∃ x : Fin r → Block α, Distinct S x ∧
      ∀ i j, {x i j 0,x i j 1,x i j 2} = A i j := by
  have hr : 4*r ≤ #(S \ T) := by rw [card_sdiff_of_subset ht]; omega
  obtain ⟨f⟩ : Nonempty ((Fin r × Fin 4) ↪ (S \ T : Finset α)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hr)
  let z (i : Fin r) (j : Fin 4) := (f (i,j)).val
  have hout (i) (j) : z i j ∈ S ∧ z i j ∉ T := mem_sdiff.mp (f (i,j)).property
  have hin (i) (j) : A i j ⊆ T := (part_support _ _).trans (h.valid i).inside
  choose x hi he hz hx using fun i j =>
    fill ((h.valid i).size j) (z i j) (fun hm => (hout i j).2 (hin _ _ hm))
  have hx' i j k hk := hin i j (hx i j k hk)
  refine ⟨x,⟨?_,?_⟩,he⟩
  · intro i j k
    by_cases e : k = 3
    · rw [e,hz]
      exact (hout i j).1
    exact ht (hx' _ _ _ e)
  intro i j k u v w eq
  by_cases a : k = 3
  · rw [a,hz] at eq
    by_cases b : w = 3
    · rw [b,hz] at eq
      have e := f.injective (Subtype.ext eq : f (i,j) = f (u,v))
      exact ⟨(Prod.mk.inj e).1,(Prod.mk.inj e).2,a.trans b.symm⟩
    exact ((hout _ _).2 (eq.symm ▸ hx' _ _ _ b)).elim
  by_cases b : w = 3
  · rw [b,hz] at eq
    exact ((hout _ _).2 (eq ▸ hx' _ _ _ a)).elim
  obtain ⟨rfl,rfl⟩ := unique_triangle h (hx i j k a) (eq.symm ▸ hx u v w b : x i j k ∈ A u v)
  exact ⟨rfl,rfl,hi i j eq⟩

end ExchangeMinor
