/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalCyclic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod

/-! # Cutting two cyclic orders at the surviving entry

A deletion schedule pairs two entries at each time. In either order read after
the survivor, every point between those two entries must have an earlier time.
-/

namespace PetalCyclic

open Finset

variable {α : Type*} [DecidableEq α] {R : Bool → α → ℕ} {S : Finset α} {s : α} {n : ℕ}

/-- Conditions on an explicit list of deleted pairs in the two orders. -/
structure Plan (R : Bool → α → ℕ) (S : Finset α) (s : α)
    (f : Fin n × Bool → α) : Prop where
  survivor : s ∈ S
  injective : Function.Injective f
  remaining : ∀ x, f x ∈ S ∧ f x ≠ s
  earlier : ∀ i x y, turn (R i s) (R i (f x)) (R i (f y)) →
    turn (R i s) (R i (f y)) (R i (f (x.1, !x.2))) → y.1 < x.1

private def prepend (a b : α) (f : Fin n × Bool → α) (x : Fin (n+1) × Bool) : α :=
  Fin.cases (if x.2 then b else a) (fun i => f (i, x.2)) x.1

private theorem front_empty {a b u : α} (h : Legal R S a b)
    (hs : s ∈ cut S a b) (hu : u ∈ cut S a b) (i : Bool)
    (hx : turn (R i s) (R i a) (R i u))
    (hy : turn (R i s) (R i u) (R i b)) : False := by
  have he := h.2.2.2 i u hu s hs
  unfold turn at *
  omega

private theorem prepend_plan {a b : α} {f : Fin n × Bool → α}
    (h : Legal R S a b) (p : Plan R (cut S a b) s f) :
    Plan R S s (prepend a b f) := by
  have hs := mem_cut.mp p.survivor
  have hf (x) := mem_cut.mp (p.remaining x).1
  refine ⟨hs.1, ?_, ?_, ?_⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [prepend, Fin.cases_zero, Fin.cases_succ]
    · cases u <;> cases v <;> simp [h.2.2.1, h.2.2.1.symm]
    · cases u <;> simp [Ne.symm (hf _).2.1, Ne.symm (hf _).2.2]
    · cases v <;> simp [(hf _).2.1, (hf _).2.2]
    · intro he
      simpa using congrArg (fun x : Fin n × Bool => (x.1.succ, x.2)) (p.injective he)
  · rintro ⟨i, u⟩
    cases i using Fin.cases with
    | zero => cases u <;> simp [prepend, h.1, h.2.1, hs.2.1.symm, hs.2.2.symm]
    | succ t =>
      simpa [prepend] using And.intro (hf (t,u)).1 (p.remaining (t,u)).2
  · rintro i ⟨j, u⟩ ⟨k, v⟩
    cases j using Fin.cases <;> cases k using Fin.cases <;>
      simp only [prepend, Fin.cases_zero, Fin.cases_succ]
    · cases u <;> cases v <;> simp [turn] <;> omega
    · rename_i k
      have hk := (p.remaining (k,v)).1
      intro h₁ h₂
      cases u
      · exact (front_empty h p.survivor hk i h₁ h₂).elim
      · rw [cut_comm] at hk
        exact (front_empty (legal_symm h) (by rw [cut_comm]; exact p.survivor) hk i h₁ h₂).elim
    · exact fun _ _ => Fin.succ_pos _
    · exact fun h₁ h₂ => Fin.succ_lt_succ_iff.mpr (p.earlier i (_,u) (_,v) h₁ h₂)

theorem plan_of_wins (hw : Wins R S n) :
    ∃ s, ∃ f : Fin n × Bool → α, Plan R S s f := by
  induction n generalizing S with
  | zero =>
    obtain ⟨s, hs⟩ := card_eq_one.mp (wins_size hw)
    subst S
    exact ⟨s, fun x => Fin.elim0 x.1, mem_singleton_self _, fun x => Fin.elim0 x.1,
      fun x => Fin.elim0 x.1, fun _ x => Fin.elim0 x.1⟩
  | succ n ih =>
    rw [Wins] at hw
    obtain ⟨a,b,h,w⟩ := hw
    obtain ⟨s,f,p⟩ := ih w
    exact ⟨s, _, prepend_plan h p⟩

private theorem covers {f : Fin n × Bool → α} (p : Plan R S s f)
    (hc : S.card = 2 * n + 1) {u : α} (hu : u ∈ S) (hne : u ≠ s) :
    ∃ t, f t = u := by
  let e : Fin n × Bool ↪ α := ⟨f, p.injective⟩
  have he : univ.map e = S.erase s := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨t, _, rfl⟩ := mem_map.mp hx
      exact mem_erase.mpr (p.remaining t).symm
    · rw [card_erase_of_mem p.survivor, hc, card_map, card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, Nat.mul_comm n]
      omega
  have h := mem_erase.mpr (And.intro hne hu)
  rw [← he] at h
  obtain ⟨x,_,hx⟩ := mem_map.mp h
  exact ⟨x,hx⟩

private theorem no_between {f : Fin (n+1) × Bool → α} (p : Plan R S s f)
    (hc : S.card = 2 * (n+1) + 1) (i : Bool) (b : Bool)
    (h : turn (R i s) (R i (f (0,b))) (R i (f (0,!b)))) :
    ∀ u ∈ S, ¬turn (R i (f (0,b))) (R i u) (R i (f (0,!b))) := by
  intro u hu ht
  have hne : u ≠ s := by
    rintro rfl
    unfold turn at *
    omega
  obtain ⟨y,rfl⟩ := covers p hc hu hne
  have hl : y.1 < (0 : Fin (n+1)) := p.earlier i (0,b) y
    (by unfold turn at *; omega) (by dsimp; unfold turn at *; omega)
  exact (Fin.not_lt_zero _) hl

private theorem legal_zero {f : Fin (n+1) × Bool → α} (p : Plan R S s f)
    (hr : ∀ i, Function.Injective (R i)) (hc : S.card = 2 * (n+1) + 1) :
    Legal R S (f (0,false)) (f (0,true)) := by
  have hne : f (0,false) ≠ f (0,true) := p.injective.ne (by simp)
  refine ⟨(p.remaining _).1, (p.remaining _).1, hne, fun i => ?_⟩
  apply (neighbours_iff (hr i) S hne).mpr
  have ha := (hr i).ne (p.remaining (0,false)).2
  have hb := (hr i).ne (p.remaining (0,true)).2
  have hab := (hr i).ne hne
  by_cases h : turn (R i s) (R i (f (0,false))) (R i (f (0,true)))
  · exact .inl fun u hu => no_between p hc i false h u (mem_cut.mp hu).1
  · have h' : turn (R i s) (R i (f (0,true))) (R i (f (0,false))) := by
      unfold turn at *
      omega
    exact .inr fun u hu => no_between p hc i true h' u (mem_cut.mp hu).1

theorem wins_of_plan (hr : ∀ i, Function.Injective (R i))
    (hc : S.card = 2 * n + 1) {f : Fin n × Bool → α} (p : Plan R S s f) :
    Wins R S n := by
  induction n generalizing S with
  | zero => simpa [Wins] using hc
  | succ n ih =>
    have h := legal_zero p hr hc
    rw [Wins]
    refine ⟨_, _, h, ih ?_ (f := fun x => f (x.1.succ,x.2)) ?_⟩
    · rw [cut, card_erase_of_mem (mem_erase.mpr ⟨h.2.2.1.symm,h.2.1⟩),
        card_erase_of_mem h.1]
      omega
    · refine ⟨mem_cut.mpr ⟨p.survivor, (p.remaining _).2.symm, (p.remaining _).2.symm⟩,
        ?_, ?_, ?_⟩
      · rintro ⟨x,b⟩ ⟨y,c⟩ he
        simpa using p.injective he
      · rintro ⟨x,b⟩
        exact ⟨mem_cut.mpr ⟨(p.remaining _).1, p.injective.ne (by simp),
          p.injective.ne (by simp)⟩, (p.remaining _).2⟩
      · rintro i ⟨x,b⟩ ⟨y,c⟩ hx hy
        exact Fin.succ_lt_succ_iff.mp (p.earlier i (x.succ,b) (y.succ,c) hx hy)

end PetalCyclic
