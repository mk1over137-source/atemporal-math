/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import Mathlib.Data.Sym.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! # Lower bounds for simultaneous gap occupancies

Fix k paired gaps. Pick disjoint sets of a gaps on each side to be empty
and put one mandatory block in every other paired gap. Extra blocks form
multisets on the remaining gaps. Reading the two zero sets recovers the split.
-/

namespace PetalGaps

open Finset

variable {r d k a t h s : ℕ}

/-- Weight for a prescribed number of empty paired gaps on each side. -/
def weight (r d k a : ℕ) : ℕ :=
  if 2*a ≤ k ∧ k ≤ d+a then
    k.choose a * (k-a).choose a * ((2*r-a+(d+a-k)).choose (d+a-k))^2
  else 0

/-- Largest lower bound from a single choice of empty gap counts. -/
def G (r d k : ℕ) : ℕ := (range (k+1)).sup (weight r d k)

theorem slice (r d k a t h s : ℕ) (ht : a + a + t = k)
    (hh : h + a = 2*r) (hs : a + t + s = d) :
    (t+a+a).choose a * (t+a).choose a * ((h+s).choose s)^2 ≤ G r d k := by
  have h₀ := le_sup (f := weight r d k) (mem_range.mpr (show a < k+1 by omega))
  have he : 2*a ≤ k ∧ k ≤ d+a := by omega
  simp only [weight, he] at h₀
  rw [show k-a = t+a by omega, show d+a-k = s by omega,
    show 2*r-a = h by omega] at h₀
  rw [show t+a+a = k by omega]
  exact h₀

/-- Extend a list of distinct gap labels by padding it with unused labels. -/
theorem extend {b m : ℕ} (hb : b ≤ k) (hk : k ≤ m) (f : Fin b ↪ Fin m) :
    ∃ e : Fin k ↪ Fin m, ∀ i, e (Fin.castLE hb i) = f i := by
  classical
  let j := Fin.castLEEmb (hb.trans hk)
  let v := j.toEquivRange.symm.trans f.toEquivRange
  let σ := Equiv.extendSubtype v
  refine ⟨(Fin.castLEEmb hk).trans σ.toEmbedding, fun i => ?_⟩
  change σ (j i) = f i
  have h : j i ∈ Set.range j := ⟨i,rfl⟩
  rw [show σ = Equiv.extendSubtype v from rfl, Equiv.extendSubtype_apply_of_mem v _ h]
  exact congrArg f (j.toEquivRange.symm_apply_apply i)

/-- An injection encoding all subsets of size a in a fixed finite set. -/
private theorem subsets (U : Finset (Fin k)) (a : ℕ) :
    ∃ g : Fin (U.card.choose a) → Finset (Fin k), Function.Injective g ∧
      ∀ i, g i ⊆ U ∧ (g i).card = a := by
  let e := (equivFinOfCardEq (card_powersetCard a U)).symm
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
    fun i => mem_powersetCard.mp (e i).property⟩

/-- Split the paired gaps into disjoint sets of forbidden gaps. -/
private theorem split_sets (k a : ℕ) :
    ∃ g : Fin (k.choose a) × Fin ((k-a).choose a) → Finset (Fin k) × Finset (Fin k),
      Function.Injective g ∧ ∀ i, (g i).1.card = a ∧ (g i).2.card = a ∧
        Disjoint (g i).1 (g i).2 := by
  have u := subsets (univ : Finset (Fin k)) a
  rw [card_univ,Fintype.card_fin] at u
  obtain ⟨A,hA,mA⟩ := u
  have v (i) : ∃ B : Fin ((k-a).choose a) → Finset (Fin k), Function.Injective B ∧
      ∀ j, B j ⊆ (A i)ᶜ ∧ (B j).card = a := by
    have x := subsets (A i)ᶜ a
    rw [card_compl,Fintype.card_fin,(mA i).2] at x
    exact x
  choose B hB mB using v
  refine ⟨fun i => (A i.1,B i.1 i.2), ?_, fun i => ⟨(mA _).2, (mB _ _).2, ?_⟩⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ e
    obtain rfl := hA (congrArg Prod.fst e)
    exact Prod.ext rfl (hB i (congrArg Prod.snd e))
  · exact disjoint_left.mpr fun _ ha hb => (mem_compl.mp ((mB _ _).1 hb)) ha

private theorem extras {m : ℕ} (X : Finset (Fin m)) (hc : X.card = h+1) (s : ℕ) :
    ∃ g : Fin ((h+s).choose s) → Fin m → ℕ, Function.Injective g ∧
      (∀ i, ∑ x, g i x = s) ∧ (∀ i x, x ∉ X → g i x = 0) := by
  have he : Fintype.card (Sym (↥X) s) = (h+s).choose s := by
    rw [Sym.card_sym_eq_choose, Fintype.card_coe, hc, show h+1+s-1 = h+s by omega]
  let e := (Fintype.equivFinOfCardEq he).symm
  let v (i) : Multiset (Fin m) := (e i).val.map Subtype.val
  refine ⟨fun i x => (v i).count x, ?_, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    exact Multiset.map_injective Subtype.val_injective (Multiset.ext.mpr (congrFun hij))
  · intro i
    rw [Multiset.sum_count_eq_card (fun _ _ => mem_univ _)]
    exact (Multiset.card_map _ _).trans (e i).property
  · intro i x hx
    apply Multiset.count_eq_zero_of_notMem
    intro h
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp h
    exact hx y.property

/-- In a single order an empty mask and an extra multiset determine an occupancy. -/
private theorem one_side (e : Fin k ↪ Fin (2*r+1)) (A : Finset (Fin k))
    (hA : A.card = a) (hh : h+a = 2*r) (hs : k-a+s = d) :
    ∃ g : Fin ((h+s).choose s) → Fin (2*r+1) → ℕ, Function.Injective g ∧
      (∀ i, ∑ x, g i x = d) ∧ (∀ i j, g i (e j) = 0 ↔ j ∈ A) := by
  let X := (A.map e)ᶜ
  let Y := Aᶜ.map e
  have hc : X.card = h+1 := by
    unfold X
    rw [card_compl, card_map, Fintype.card_fin, hA]
    omega
  obtain ⟨f,hf,mf,zf⟩ := extras X hc s
  let g (i x) := (if x ∈ Y then 1 else 0) + f i x
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i j he
    exact hf (funext fun x => Nat.add_left_cancel (congrFun he x))
  · intro i
    simp only [g, sum_add_distrib, mf, ← sum_filter]
    have he : univ.filter (fun x => x ∈ Y) = Y := by ext; simp
    rw [he, sum_const, smul_eq_mul, Nat.mul_one]
    simp [Y, card_compl, hA, hs]
  · intro i j
    by_cases hj : j ∈ A
    · have hz := zf i (e j) (by simp [X, hj])
      simp [g, Y, hj, hz]
    · simp [g, Y, hj]

/-- Occupancy vectors for two orders with all specified pairs blocked. -/
structure Allocation {m : ℕ} (e l : Fin k ↪ Fin m) (d : ℕ) where
  /-- Occupation numbers in position order. -/
  pos : Fin m → ℕ
  /-- Occupation numbers in height order. -/
  ht : Fin m → ℕ
  pos_sum : ∑ x, pos x = d
  ht_sum : ∑ x, ht x = d
  blocked : ∀ i, 0 < pos (e i) ∨ 0 < ht (l i)

private theorem both_sides (e l : Fin k ↪ Fin (2*r+1))
    (hh : h+a = 2*r) (hs : k-a+s = d) :
    ∃ b : (Fin (k.choose a) × Fin ((k-a).choose a)) ×
      (Fin ((h+s).choose s) × Fin ((h+s).choose s)) → Allocation e l d,
      Function.Injective b := by
  obtain ⟨M,hM,mM⟩ := split_sets k a
  choose P hP pP zP using fun i => one_side e (M i).1 (mM i).1 hh hs
  choose H hH pH zH using fun i => one_side l (M i).2 (mM i).2.1 hh hs
  have ok (i u v j) : 0 < P i u (e j) ∨ 0 < H i v (l j) := by
    by_cases h₁ : P i u (e j) = 0
    · refine .inr (Nat.pos_of_ne_zero fun h₂ => ?_)
      exact disjoint_left.mp (mM i).2.2 ((zP i u j).mp h₁) ((zH i v j).mp h₂)
    · exact .inl (Nat.pos_of_ne_zero h₁)
  refine ⟨fun ⟨i,u,v⟩ => ⟨P i u, H i v, pP i u, pH i v, ok i u v⟩, ?_⟩
  rintro ⟨i,u,v⟩ ⟨j,w,z⟩ he
  have h₁ : P i u = P j w := congrArg Allocation.pos he
  have h₂ : H i v = H j z := congrArg Allocation.ht he
  have hij : i = j := by
    apply hM
    apply Prod.ext
    · ext x
      rw [← zP i u, ← zP j w, h₁]
    · ext x
      rw [← zH i v, ← zH j z, h₂]
  subst j
  exact Prod.ext rfl (Prod.ext (hP i h₁) (hH i h₂))

/-- Every faithful realization of allocations gives at least G configurations. -/
theorem lower {β : Type*} [Finite β] (e l : Fin k ↪ Fin (2*r+1))
    (f : Allocation e l d → β) (hf : Function.Injective f) :
    G r d k ≤ Nat.card β := by
  unfold G
  apply Finset.sup_le
  intro a _
  unfold weight
  split
  next hv =>
      have hk : k ≤ 2*r+1 := by
        simpa using Fintype.card_le_of_injective e e.injective
      obtain ⟨b,hb⟩ := both_sides (h := 2*r-a) (s := d+a-k) (d := d)
        (a := a) e l (by omega) (by omega)
      simpa only [Nat.card_prod, Nat.card_fin, pow_two] using
        Nat.card_le_card_of_injective (f ∘ b) (hf.comp hb)
  · exact Nat.zero_le _

end PetalGaps
