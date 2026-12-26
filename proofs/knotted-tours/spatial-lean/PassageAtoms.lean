/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof for the Hamiltonian knots manuscript.
-/
import Exchange
import MixedWalsh

/-! # From crossing passages to bounds on atoms

A subset lists the negative bits. This identifies the traversal-order
differences with the alternating sums over coordinate faces, including
the sign, and connects the exchange lemma to both finite estimates.
-/

open Finset FiniteAtoms
open scoped symmDiff

namespace PassageAtoms

variable {ι : Type*} [DecidableEq ι]

/-- True selects the positive alternative. -/
def state (x : Finset ι) (i : ι) : Bool := decide (i ∉ x)

private theorem update_pos {x : Finset ι} {i : ι} (h : i ∉ x) :
    Function.update (state x) i true = state x := by
  ext j
  by_cases e : j = i <;> simp [e,state,h]

private theorem update_neg {x T : Finset ι} {i : ι} (h : i ∉ x) :
    Function.update (state (x ∆ T)) i false = state (x ∆ insert i T) := by
  ext j
  by_cases e : j = i <;> simp [e,state,h,mem_symmDiff]

theorem convert_diff (f : Exchange.Cube ι) (l : List ι) (hl : l.Nodup)
    (x : Finset ι) (hx : Disjoint x l.toFinset) :
    Exchange.diff l f (state x) = MixedWalsh.diff (f ∘ state) l.toFinset x := by
  induction l generalizing f with
  | nil => simp [Exchange.diff,MixedWalsh.diff,Finset.symmDiff_def]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,disjoint_insert_right] at hx
    have ha : i ∉ l.toFinset := by simpa
    rw [Exchange.diff,LinearMap.comp_apply,ih _ hl hx.2,List.toFinset_cons]
    unfold MixedWalsh.diff
    rw [sum_powerset_insert ha, ← sum_add_distrib]
    refine sum_congr rfl fun T ht => ?_
    have hn : i ∉ T := fun h => ha (mem_powerset.mp ht h)
    have hz : i ∉ x ∆ T := by simp [mem_symmDiff,hx.1,hn]
    simp only [Function.comp_apply,Exchange.delta,LinearMap.coe_mk,AddHom.coe_mk,
      update_pos hz,update_neg hx.1, card_insert_of_notMem hn, pow_succ]
    ring

/-- Passage data for every five positions in some traversal order and for
a family of disjoint four-position witnesses. The nonzero requirement is
on the pairing sum of the symbol and linking numbers. -/
def Witness (f : Exchange.Cube ι) (m : ℕ) : Prop :=
  (∀ B : Finset ι, #B = 5 → ∃ l : List ι, ∃ L W, l.Nodup ∧ l.toFinset = B ∧
    Exchange.Sweep L 2 l W f) ∧
  ∃ l : Fin (m/2) → List ι, Pairwise (Function.onFun Disjoint (fun i => (l i).toFinset)) ∧
    (∀ i, (l i).Nodup) ∧ (∀ i, (l i).length = 4) ∧
    ∀ i, ∃ L W, Exchange.Sweep L 2 (l i) W f ∧ Exchange.total L W 2 (l i) ≠ 0

theorem faces {f : Exchange.Cube ι} {m : ℕ} (h : Witness f m) :
    MixedWalsh.Faces (f ∘ state) m := by
  constructor
  · intro B hb x hx
    obtain ⟨l,L,W,hl,rfl,hs⟩ := h.1 B hb
    rw [← convert_diff _ _ hl _ hx,Exchange.vanish L W hs]
    · rfl
    · rw [List.toFinset_card_of_nodup hl] at hb
      omega
  obtain ⟨l,hp,hn,hl,ht⟩ := h.2
  refine ⟨fun i => (l i).toFinset,hp,fun i => ?_,fun i => ?_⟩
  · exact (List.toFinset_card_of_nodup (hn i)).trans (hl i)
  obtain ⟨L,W,hs,hne⟩ := ht i
  refine ⟨∅, ?_⟩
  rw [← convert_diff _ _ (hn i) _ (by simp), Exchange.exchange L W hs (by rw [hl])]
  exact hne

variable [Fintype ι] {Ω : Type*} [Fintype Ω] [Nonempty Ω] {Z : ℕ → Ω → ℕ} {n : ℕ}

/-- Both bounds on the largest integer atom from local passage hypotheses. -/
theorem bounds (hn : 0 < n) (hZ : Trials Z (n/8) rate) (f : Ω → Exchange.Cube ι)
    (h : ∀ ω, Witness (f ω) (Z (n/8) ω)) :
    let p := MixedWalsh.pStar (Function.uncurry (fun ω => f ω ∘ state))
    tail (n/8)/16 ≤ 1-p ∧ p^2 ≤ 1032696 / (5*n) :=
  MixedWalsh.pStar_bounds (A := fun ω => f ω ∘ state) hn hZ (fun ω => faces (h ω))

/-- In particular, more than one tour in 840 misses any prescribed label
once the sample is realized by these trials and passages. -/
theorem away (hn : 16 ≤ n) (hZ : Trials Z (n/8) rate) {K : Type*} [DecidableEq K]
    (knot : Ω → (ι → Bool) → K) (I : K → ℤ)
    (h : ∀ ω, Witness (fun b => (I (knot ω b) : ℝ)) (Z (n/8) ω)) (k : K) :
    1/840 < (#{z : Ω × Finset ι | knot z.1 (state z.2) ≠ k} : ℝ) /
      Fintype.card (Ω × Finset ι) :=
  MixedWalsh.away_sixteen (ι := ι) hn hZ (fun z => knot z.1 (state z.2)) I (fun ω => faces (h ω)) k

end PassageAtoms
