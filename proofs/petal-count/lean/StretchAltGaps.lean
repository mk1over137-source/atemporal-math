/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAltAlgebra
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Sym.Card

/-!
# Occupancies of gaps with blocked pairs

Weak compositions of d on a finite set of gaps, with prescribed occupied gaps, and pairs of
such compositions in which every member of a list of paired gaps is occupied on one side.
-/

namespace StretchAlt

open Finset

variable {ι κ Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype Y]
  {d : ℕ}

/-- Weak compositions of d on ι that are positive on Q. -/
def comp (Q : Finset ι) (d : ℕ) : Finset (ι → ℕ) :=
  (piAntidiag univ d).filter fun a => ∀ x ∈ Q, 0 < a x

/-- Occupied gaps. -/
def supp (a : ι → ℕ) : Finset ι := univ.filter fun x => 0 < a x

/-- Pairs of weak compositions with every paired gap (e x, l x) occupied in at least one order. -/
def pairs (e l : κ → ι) (d : ℕ) : Finset ((ι → ℕ) × (ι → ℕ)) :=
  (piAntidiag univ d ×ˢ piAntidiag univ d).filter fun p => ∀ x, 0 < p.1 (e x) ∨ 0 < p.2 (l x)

theorem mem_pairs {e l : κ → ι} {p : (ι → ℕ) × (ι → ℕ)} :
    p ∈ pairs e l d ↔
      (∑ x, p.1 x = d ∧ ∑ x, p.2 x = d) ∧ ∀ x, 0 < p.1 (e x) ∨ 0 < p.2 (l x) := by
  simp [pairs]

omit [Fintype ι] in
theorem card_anti (s : Finset ι) (n : ℕ) : #(piAntidiag s n) = (#s).multichoose n := by
  rw [← card_finsuppAntidiag_nat_eq_multichoose]
  simp [finsuppAntidiag]

theorem mem_comp {Q : Finset ι} {a : ι → ℕ} :
    a ∈ comp Q d ↔ ∑ x, a x = d ∧ ∀ x ∈ Q, 0 < a x := by
  simp [comp]

theorem comp_insert (Q : Finset ι) (g : ι) (d : ℕ) :
    (comp Q d).filter (fun a => 0 < a g) = comp (insert g Q) d := by
  ext a
  simp only [mem_filter, mem_comp, mem_insert, forall_eq_or_imp]
  tauto

private theorem sum_ind (Q : Finset ι) : ∑ x, (if x ∈ Q then 1 else 0) = #Q := by simp

theorem card_comp (Q : Finset ι) (d : ℕ) :
    #(comp Q d) = if #Q ≤ d then (Fintype.card ι).multichoose (d - #Q) else 0 := by
  split
  next h =>
    rw [← card_univ, ← card_anti]
    refine card_nbij' (fun a x => a x - if x ∈ Q then 1 else 0)
      (fun a x => a x + if x ∈ Q then 1 else 0) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨hs, hp⟩ := mem_comp.mp ha
      have e : ∑ x, (a x - if x ∈ Q then 1 else 0) + #Q = d := by
        rw [← sum_ind Q, ← sum_add_distrib, ← hs]
        refine sum_congr rfl fun x _ => ?_
        split
        next hx => have := hp x hx; omega
        next => rfl
      exact mem_piAntidiag.mpr ⟨Nat.eq_sub_of_add_eq e, fun i _ => mem_univ i⟩
    · intro a ha
      have hs := (mem_piAntidiag.mp ha).1
      refine mem_comp.mpr ⟨?_, fun x hx => by simp [hx]⟩
      rw [sum_add_distrib, sum_ind, hs]
      omega
    · intro a ha
      funext x
      have hp := (mem_comp.mp ha).2 x
      dsimp only
      split
      next hx => have := hp hx; omega
      next => rfl
    · intro a _
      funext x
      exact Nat.add_sub_cancel _ _
  next h =>
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun a ha => h ?_)
    obtain ⟨hs, hp⟩ := mem_comp.mp ha
    calc
      #Q = ∑ x ∈ Q, 1 := by simp
      _ ≤ ∑ x ∈ Q, a x := sum_le_sum hp
      _ ≤ ∑ x, a x := sum_le_sum_of_subset (subset_univ _)
      _ = d := hs

/-- Neighbouring values of the number of weak compositions. -/
theorem mch_step (m k : ℕ) : (m + k) * m.multichoose k = (k + 1) * m.multichoose (k + 1) := by
  cases m with
  | zero => cases k <;> simp
  | succ m =>
    rw [Nat.multichoose_eq, Nat.multichoose_eq, show m + 1 + k - 1 = m + k by omega,
      show m + 1 + (k+1) - 1 = m + k + 1 by omega, show m + 1 + k = m + k + 1 by omega,
      Nat.add_one_mul_choose_eq, mul_comm]

/-- A gap that need not be occupied is occupied with probability at most d / #ι. -/
theorem comp_hit (Q : Finset ι) {g : ι} (hg : g ∉ Q) (d : ℕ) :
    Fintype.card ι * #((comp Q d).filter fun a => 0 < a g) ≤ d * #(comp Q d) := by
  rw [comp_insert, card_comp, card_comp, card_insert_of_notMem hg]
  by_cases h : #Q + 1 ≤ d
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, d - #Q = k + 1 := ⟨d - #Q - 1, by omega⟩
    rw [hk, show d - (#Q + 1) = k by omega]
    calc
      _ ≤ (Fintype.card ι + k) * (Fintype.card ι).multichoose k :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ = (k+1) * (Fintype.card ι).multichoose (k+1) := mch_step _ _
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [ite_eq_right h, Nat.mul_zero]
    exact Nat.zero_le _

/-- The mean of d minus the number of occupied gaps is at most d (d-1) / #ι. -/
theorem comp_excess (Q : Finset ι) (d : ℕ) :
    Fintype.card ι * ∑ a ∈ comp Q d, (d - #(supp a)) ≤ d * (d-1) * #(comp Q d) := by
  by_cases h : #Q ≤ d
  swap
  · have := card_comp Q d
    rw [ite_eq_right h, card_eq_zero] at this
    simp [this]
  have hsupp : ∀ a ∈ comp Q d, #(supp a) ≤ d := by
    intro a ha
    rw [← (mem_comp.mp ha).1, supp, card_filter]
    refine sum_le_sum fun x _ => ?_
    split <;> omega
  have h₁ : ∑ a ∈ comp Q d, (d - #(supp a)) + ∑ a ∈ comp Q d, #(supp a) = d * #(comp Q d) := by
    rw [← sum_add_distrib, sum_congr rfl (fun a ha => Nat.sub_add_cancel (hsupp a ha))]
    simp [mul_comm]
  have h₂ : ∑ a ∈ comp Q d, #(supp a) = ∑ g, #(comp (insert g Q) d) := by
    simp only [supp, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← comp_insert, card_filter]
  have h₃ : ∑ g, #(comp (insert g Q) d) = #Q * #(comp Q d) + (Fintype.card ι - #Q) *
      if #Q + 1 ≤ d then (Fintype.card ι).multichoose (d - (#Q + 1)) else 0 := by
    rw [← sum_add_sum_compl Q]
    congr 1
    · rw [sum_congr rfl (fun g hg => by rw [insert_eq_self.mpr hg])]
      simp
    · rw [sum_congr rfl (fun g hg => by
        rw [card_comp, card_insert_of_notMem (mem_compl.mp hg)])]
      simp [card_compl]
  rw [h₂, h₃] at h₁
  have hc := card_comp Q d
  rw [ite_eq_left h] at hc
  have hq : #Q ≤ Fintype.card ι := card_le_univ Q
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hq
  by_cases hk : #Q + 1 ≤ d
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hs := mch_step (Fintype.card ι) k
    rw [show #Q + 1 + k - #Q = k + 1 by omega] at hc
    rw [ite_eq_left hk, Nat.add_sub_cancel_left, hc, show Fintype.card ι - #Q = w by omega] at h₁
    rw [hc]
    generalize ∑ a ∈ comp Q (#Q + 1 + k), (#Q + 1 + k - #(supp a)) = T at h₁ ⊢
    generalize (Fintype.card ι).multichoose (k+1) = N at hs h₁ ⊢
    generalize (Fintype.card ι).multichoose k = N' at hs h₁ ⊢
    have hT : T = (#Q + k) * N' := by
      rw [hw] at hs
      zify at hs h₁ ⊢
      linear_combination h₁ - hs
    calc
      _ ≤ (#Q + k) * ((Fintype.card ι + k) * N') := by
        rw [hT, mul_left_comm]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      _ = (#Q + k) * (k+1) * N := by rw [hs, mul_assoc]
      _ ≤ _ := by
        rw [mul_comm (#Q + 1 + k)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  · have hd : #Q = d := by omega
    rw [ite_eq_right hk, Nat.mul_zero, hd] at h₁
    have : ∑ a ∈ comp Q d, (d - #(supp a)) = 0 := by omega
    rw [this, Nat.mul_zero]
    exact Nat.zero_le _

omit [Fintype ι] in
/-- Pairs of weak compositions supported in X and in Y with the pairs in T blocked. -/
private theorem card_pairs_aux [DecidableEq κ] (e l : κ → ι) (he : Function.Injective e)
    (hl : Function.Injective l) (d : ℕ) (T : Finset κ) :
    ∀ (X Y : Finset ι) (m : ℕ), #X = m → #Y = m → (∀ x ∈ T, e x ∈ X) → (∀ x ∈ T, l x ∈ Y) →
      (#((piAntidiag X d ×ˢ piAntidiag Y d).filter
        fun p => ∀ x ∈ T, 0 < p.1 (e x) ∨ 0 < p.2 (l x)) : ℤ) = D m d #T := by
  induction T using Finset.induction_on with
  | empty =>
    intro X Y m hX hY _ _
    simp [card_anti, hX, hY, D, sq]
  | insert x T hx ih =>
    intro X Y m hX hY h₁ h₂
    rw [card_insert_of_notMem hx, D,
      ← ih X Y m hX hY (fun z hz => h₁ z (mem_insert_of_mem hz))
        (fun z hz => h₂ z (mem_insert_of_mem hz)),
      ← ih (X.erase (e x)) (Y.erase (l x)) (m-1)
        (by rw [card_erase_of_mem (h₁ x (mem_insert_self _ _)), hX])
        (by rw [card_erase_of_mem (h₂ x (mem_insert_self _ _)), hY])
        (fun z hz => mem_erase.mpr ⟨fun h => hx (he h ▸ hz), h₁ z (mem_insert_of_mem hz)⟩)
        (fun z hz => mem_erase.mpr ⟨fun h => hx (hl h ▸ hz), h₂ z (mem_insert_of_mem hz)⟩),
      eq_sub_iff_add_eq,
      ← card_filter_add_card_filter_not (s := (piAntidiag X d ×ˢ piAntidiag Y d).filter
        fun p => ∀ x ∈ T, 0 < p.1 (e x) ∨ 0 < p.2 (l x))
        (fun p => 0 < p.1 (e x) ∨ 0 < p.2 (l x))]
    have hz : ∀ (Z : Finset ι) (g : ι) (a : ι → ℕ),
        a ∈ piAntidiag (Z.erase g) d ↔ a ∈ piAntidiag Z d ∧ a g = 0 := by
      intro Z g a
      simp only [mem_piAntidiag, mem_erase]
      constructor
      · rintro ⟨h, h'⟩
        have h₀ : a g = 0 := by by_contra hn; exact (h' g hn).1 rfl
        exact ⟨⟨by rw [← h, sum_erase _ h₀], fun i hi => (h' i hi).2⟩, h₀⟩
      · rintro ⟨⟨h, h'⟩, h₀⟩
        exact ⟨by rw [sum_erase _ h₀, h], fun i hi => ⟨fun e => hi (e ▸ h₀), h' i hi⟩⟩
    push_cast
    congr 3
    · ext p
      simp only [mem_filter, mem_product, mem_insert, forall_eq_or_imp]
      tauto
    · ext p
      simp only [mem_filter, mem_product, hz, not_or, Nat.pos_iff_ne_zero, not_not]
      tauto

theorem card_pairs {e l : κ → ι} (he : Function.Injective e) (hl : Function.Injective l) (d : ℕ) :
    (#(pairs e l d) : ℤ) = D (Fintype.card ι) d (Fintype.card κ) := by
  classical
  have h := card_pairs_aux e l he hl d univ univ univ _ rfl rfl (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _)
  simpa [pairs] using h

/-- Position gaps that must be occupied when the height occupancy is b. -/
def need (e l : κ → ι) (b : ι → ℕ) : Finset ι := (univ.filter fun x => b (l x) = 0).image e

/-- Sum over the first components for each second component. -/
theorem sum_pairs {R : Type*} [AddCommMonoid R] (e l : κ → ι) (d : ℕ)
    (f : (ι → ℕ) → (ι → ℕ) → R) :
    ∑ p ∈ pairs e l d, f p.1 p.2 =
      ∑ b ∈ piAntidiag univ d, ∑ a ∈ comp (need e l b) d, f a b := by
  rw [pairs, sum_filter, sum_product_right]
  refine sum_congr rfl fun b _ => ?_
  rw [comp, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp only [need, mem_image, mem_filter, mem_univ, true_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eq_iff_iff]
  refine forall_congr' fun x => ?_
  rw [Nat.pos_iff_ne_zero (n := b (l x)), or_iff_not_imp_right, not_not]

theorem sum_pairs_swap {R : Type*} [AddCommMonoid R] (e l : κ → ι) (d : ℕ)
    (f : (ι → ℕ) → (ι → ℕ) → R) :
    ∑ p ∈ pairs e l d, f p.1 p.2 = ∑ p ∈ pairs l e d, f p.2 p.1 := by
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    intro p hp
    simp only [pairs, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨hp.1.symm, fun x => (hp.2 x).symm⟩

theorem card_pairs_filter (e l : κ → ι) (d : ℕ) (R : (ι → ℕ) → (ι → ℕ) → Prop)
    [∀ a b, Decidable (R a b)] :
    #((pairs e l d).filter fun p => R p.1 p.2) =
      ∑ p ∈ pairs e l d, (fun a b => if R a b then 1 else 0) p.1 p.2 := card_filter _ _

theorem pairs_excess (e l : κ → ι) (d : ℕ) :
    Fintype.card ι * ∑ p ∈ pairs e l d, (d - #(supp p.1)) ≤ d * (d-1) * #(pairs e l d) := by
  rw [sum_pairs e l d (fun a _ => d - #(supp a)), card_eq_sum_ones,
    sum_pairs e l d (fun _ _ => 1), mul_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← card_eq_sum_ones]
  exact comp_excess _ d

/-- One gap g that is never needed when R holds in the other order. -/
theorem pairs_hit (e l : κ → ι) (d : ℕ) (g : ι) (R : (ι → ℕ) → Prop) [DecidablePred R]
    (h : ∀ b, R b → g ∉ need e l b) :
    Fintype.card ι * #((pairs e l d).filter fun p => 0 < p.1 g ∧ R p.2) ≤
      d * #((pairs e l d).filter fun p => R p.2) := by
  rw [card_pairs_filter e l d (fun a b => 0 < a g ∧ R b),
    card_pairs_filter e l d (fun _ b => R b),
    sum_pairs e l d (fun a b => if 0 < a g ∧ R b then 1 else 0),
    sum_pairs e l d (fun _ b => if R b then 1 else 0), mul_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  by_cases hb : R b
  · simp only [hb, and_true, ite_true]
    rw [← card_filter, ← card_eq_sum_ones]
    exact comp_hit _ (h b hb) d
  · simp [hb]

theorem pairs_hit' (e l : κ → ι) (d : ℕ) (g : ι) (R : (ι → ℕ) → Prop) [DecidablePred R]
    (h : ∀ a, R a → g ∉ need l e a) :
    Fintype.card ι * #((pairs e l d).filter fun p => 0 < p.2 g ∧ R p.1) ≤
      d * #((pairs e l d).filter fun p => R p.1) := by
  have h' := pairs_hit l e d g R h
  rwa [card_pairs_filter l e d (fun a b => 0 < a g ∧ R b),
    card_pairs_filter l e d (fun _ b => R b),
    sum_pairs_swap l e d (fun a b => if 0 < a g ∧ R b then 1 else 0),
    sum_pairs_swap l e d (fun _ b => if R b then 1 else 0),
    ← card_pairs_filter e l d (fun a b => 0 < b g ∧ R a),
    ← card_pairs_filter e l d (fun a _ => R a)] at h'

/-- The mean number of touching pairs of blocks at the old entries y. The entry y has the
position gaps s y b and the height gaps t y b. -/
theorem pairs_touch {e l : κ → ι} (he : Function.Injective e) (hl : Function.Injective l)
    (s t : Y → Bool → ι) (hY : Fintype.card Y ≤ Fintype.card ι)
    (h₂ : ∀ y b x, t y b = l x → ∃ b', s y b' = e x)
    (h₃ : ∀ y b b' x x', s y b = e x → s y b' = e x' → x = x')
    (h₄ : ∀ x, #{y | ∃ b, s y b = e x} ≤ 2) (d : ℕ) :
    Fintype.card ι * ∑ p ∈ pairs e l d, ∑ y, #{b | 0 < p.1 (s y b)} * #{b | 0 < p.2 (t y b)} ≤
      20 * d^2 * #(pairs e l d) := by
  classical
  let H (y : Y) (b b' : Bool) := #((pairs e l d).filter fun p => 0 < p.1 (s y b) ∧ 0 < p.2 (t y b'))
  let N := #(pairs e l d)
  let M := Fintype.card ι
  have need_mem {f g : κ → ι} {a : ι → ℕ} {z : ι} (h : z ∈ need f g a) :
      ∃ x, a (g x) = 0 ∧ z = f x := by
    simp only [need, mem_image, mem_filter, mem_univ, true_and] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, hx, rfl⟩
  -- an unneeded gap of the height order
  have single (y : Y) (b' : Bool) (h : ∀ x, t y b' ≠ l x) :
      M * #((pairs e l d).filter fun p => 0 < p.2 (t y b')) ≤ d * N := by
    have h' := pairs_hit' e l d (t y b') (fun _ => True) (fun a _ hn => by
      obtain ⟨x, -, hx⟩ := need_mem hn
      exact h x hx)
    simpa using h'
  -- every pair of gaps at one entry
  have any (y : Y) (b b' : Bool) : M * H y b b' ≤ d * N := by
    by_cases h : ∃ x, t y b' = l x
    · obtain ⟨x, hx⟩ := h
      refine (pairs_hit e l d (s y b) (fun a => 0 < a (t y b')) ?_).trans
        (Nat.mul_le_mul_left _ (card_filter_le _ _))
      intro a ha hn
      obtain ⟨z, hz, hz'⟩ := need_mem hn
      obtain ⟨c, hc⟩ := h₂ y b' x hx
      obtain rfl := h₃ y b c z x hz' hc
      rw [hx, hz] at ha
      omega
    · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (single y b' (not_exists.mp h))
      exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
  -- entries that touch no paired gap
  have free (y : Y) (h : ∀ b x, s y b ≠ e x) (b b' : Bool) : M * (M * H y b b') ≤ d^2 * N := by
    have h' : ∀ x, t y b' ≠ l x := fun x hx => by
      obtain ⟨c, hc⟩ := h₂ y b' x hx
      exact h c x hc
    calc
      _ ≤ M * (d * #((pairs e l d).filter fun p => 0 < p.2 (t y b'))) := by
        refine Nat.mul_le_mul_left _ (pairs_hit e l d (s y b) (fun a => 0 < a (t y b')) ?_)
        intro a _ hn
        obtain ⟨x, -, hx⟩ := need_mem hn
        exact h b x hx
      _ = d * (M * #((pairs e l d).filter fun p => 0 < p.2 (t y b'))) := by ring
      _ ≤ d * (d * N) := Nat.mul_le_mul_left _ (single y b' h')
      _ = _ := by ring
  have expand : ∑ p ∈ pairs e l d, ∑ y, #{b | 0 < p.1 (s y b)} * #{b | 0 < p.2 (t y b)} =
      ∑ y, ∑ b, ∑ b', H y b b' := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [H, card_filter]
    rw [sum_congr rfl fun p _ => sum_mul_sum _ _ _ _, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b' _ => sum_congr rfl fun p _ => ?_
    by_cases h₁ : 0 < p.1 (s y b) <;> by_cases h₂ : 0 < p.2 (t y b') <;> simp [h₁, h₂]
  rw [expand]
  let U : Finset Y := univ.filter fun y => ∃ x b, s y b = e x
  rw [← sum_add_sum_compl U, mul_add]
  have four (f : Bool → Bool → ℕ) (c m : ℕ) (h : ∀ b b', m * f b b' ≤ c) :
      m * ∑ b, ∑ b', f b b' ≤ 4 * c := by
    simp only [Fintype.sum_bool, mul_add]
    have := h true true
    have := h true false
    have := h false true
    have := h false false
    omega
  have p₁ : M * ∑ y ∈ U, ∑ b, ∑ b', H y b b' ≤ 16 * d^2 * N := by
    by_cases hN : N = 0
    · have : pairs e l d = ∅ := card_eq_zero.mp hN
      simp [H, this]
    have hk : Fintype.card κ ≤ 2 * d := by
      obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hN)
      simp only [pairs, mem_filter, mem_product, mem_piAntidiag] at hp
      have bound (f : κ → ι) (hf : Function.Injective f) (a : ι → ℕ) (ha : ∑ x, a x = d) :
          #{x | 0 < a (f x)} ≤ d := by
        calc
          _ = ∑ x ∈ univ.filter (fun x => 0 < a (f x)), 1 := card_eq_sum_ones _
          _ ≤ ∑ x ∈ univ.filter (fun x => 0 < a (f x)), a (f x) :=
            sum_le_sum fun x hx => (mem_filter.mp hx).2
          _ = ∑ z ∈ (univ.filter (fun x => 0 < a (f x))).map ⟨f, hf⟩, a z := by
            rw [sum_map]; rfl
          _ ≤ ∑ x, a x := sum_le_sum_of_subset (subset_univ _)
          _ = d := ha
      have h := card_union_le (univ.filter fun x => 0 < p.1 (e x))
        (univ.filter fun x => 0 < p.2 (l x))
      rw [← filter_or, filter_true_of_mem (fun x _ => hp.2 x), card_univ] at h
      have := bound e he p.1 hp.1.1.1
      have := bound l hl p.2 hp.1.2.1
      omega
    have hU : #U ≤ 2 * Fintype.card κ := by
      have : U ⊆ univ.biUnion fun x => univ.filter fun y => ∃ b, s y b = e x := by
        intro y hy
        obtain ⟨x, b, h⟩ := (mem_filter.mp hy).2
        exact mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨mem_univ _, b, h⟩⟩
      refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ 2 fun x _ => h₄ x).trans ?_)
      rw [card_univ, mul_comm]
    calc
      _ = ∑ y ∈ U, M * ∑ b, ∑ b', H y b b' := mul_sum _ _ _
      _ ≤ ∑ _y ∈ U, 4 * (d * N) := sum_le_sum fun y _ => four _ _ _ (any y)
      _ = #U * (4 * (d * N)) := by simp
      _ ≤ (4 * d) * (4 * (d * N)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have p₂ : M * ∑ y ∈ Uᶜ, ∑ b, ∑ b', H y b b' ≤ 4 * d^2 * N := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · rw [hM, Nat.zero_mul]
      exact Nat.zero_le _
    refine Nat.le_of_mul_le_mul_left ?_ hM
    calc
      _ = ∑ y ∈ Uᶜ, (M * M) * ∑ b, ∑ b', H y b b' := by rw [← mul_assoc, mul_sum]
      _ ≤ ∑ _y ∈ Uᶜ, 4 * (d^2 * N) := by
        refine sum_le_sum fun y hy => four _ _ _ fun b b' => ?_
        rw [mul_assoc]
        refine free y (fun b x h => ?_) b b'
        exact (mem_compl.mp hy) (mem_filter.mpr ⟨mem_univ _, x, b, h⟩)
      _ = #Uᶜ * (4 * (d^2 * N)) := by simp
      _ ≤ M * (4 * (d^2 * N)) := Nat.mul_le_mul_right _ ((card_le_univ _).trans hY)
      _ = _ := by ring
  calc
    _ ≤ 16 * d^2 * N + 4 * d^2 * N := Nat.add_le_add p₁ p₂
    _ = _ := by ring

end StretchAlt
