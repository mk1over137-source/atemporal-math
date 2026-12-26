/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof.
-/
import PetalMarks
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fin.Tuple.Sort

/-! # Odd block patterns in the cyclic deletion recurrence -/

namespace PetalPattern

open Finset PetalCyclic PetalMarks

noncomputable section

variable {N t : ℕ}

/-- Relative permutation on the blocks indexed by S in position order.
Both enumerations are increasing. -/
def Pattern (S : Finset (Fin t)) (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin S.card) :=
  (rerank σ S rfl).choose

theorem Pattern_spec (S : Finset (Fin t)) (σ : Equiv.Perm (Fin t)) (j : Fin S.card) :
    σ (S.orderEmbOfFin rfl j) =
      (S.map σ.toEmbedding).orderEmbOfFin (by simp) (Pattern S σ j) :=
  (rerank σ S rfl).choose_spec.1 j

theorem Pattern_lt (S : Finset (Fin t)) (σ : Equiv.Perm (Fin t)) (i j : Fin S.card) :
    Pattern S σ i < Pattern S σ j ↔ σ (S.orderEmbOfFin rfl i) < σ (S.orderEmbOfFin rfl j) := by
  rw [Pattern_spec, Pattern_spec, OrderEmbedding.lt_iff_lt]

private def lifted (S : Finset (Fin t)) (v : Equiv.Perm (Fin S.card)) : Equiv.Perm (Fin t) :=
  v.extendDomain (S.orderIsoOfFin rfl).toEquiv

private theorem lifted_mem (S : Finset (Fin t)) (v : Equiv.Perm (Fin S.card))
    (j : Fin S.card) : lifted S v (S.orderEmbOfFin rfl j) = S.orderEmbOfFin rfl (v j) :=
  v.extendDomain_apply_image (S.orderIsoOfFin rfl).toEquiv j

private theorem image_lift (S : Finset (Fin t)) (σ : Equiv.Perm (Fin t))
    (v : Equiv.Perm (Fin S.card)) :
    S.map (σ * lifted S v).toEmbedding = S.map σ.toEmbedding := by
  have hs : S.map (lifted S v).toEmbedding = S := by
    apply eq_of_subset_of_card_le _ (by simp)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    have hy' : y ∈ univ.map (S.orderEmbOfFin rfl).toEmbedding := by
      rwa [map_orderEmbOfFin_univ]
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy'
    exact (lifted_mem S v j).symm ▸ S.orderEmbOfFin_mem rfl (v j)
  have he := map_map (lifted S v).toEmbedding σ.toEmbedding S
  rw [hs] at he
  exact he.symm

theorem Pattern_mul (S : Finset (Fin t)) (σ : Equiv.Perm (Fin t))
    (v : Equiv.Perm (Fin S.card)) :
    Pattern S (σ * lifted S v) = Pattern S σ * v := by
  apply Equiv.ext
  intro i
  have h₁ := Pattern_spec S (σ * lifted S v) i
  rw [Equiv.Perm.mul_apply, lifted_mem, Pattern_spec] at h₁
  simp only [image_lift] at h₁
  exact ((S.map σ.toEmbedding).orderEmbOfFin (show #(S.map σ.toEmbedding) = S.card by
    simp)).injective h₁.symm

private theorem same_size (S : Finset (Fin t)) (p q : Equiv.Perm (Fin S.card)) :
    #{σ | Pattern S σ = p} = #{σ | Pattern S σ = q} := by
  let v := p⁻¹ * q
  have he (σ : Equiv.Perm (Fin t)) :
      Pattern S σ = p ↔ Pattern S (σ * lifted S v) = q := by
    rw [Pattern_mul, show q = p * v by simp [v], mul_left_inj]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulRight (lifted S v)) he)

theorem fiber_card (S : Finset (Fin t)) (p : Equiv.Perm (Fin S.card)) :
    #{σ | Pattern S σ = p} = t.factorial / S.card.factorial := by
  have h := sum_fiberwise univ (Pattern S) (fun _ => (1:ℕ))
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_univ, Fintype.card_perm,
    Fintype.card_fin] at h
  simp_rw [fun q => same_size S q p] at h
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_perm,
    Fintype.card_fin] at h
  rw [← h, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

/-- Count permutations of all blocks whose restriction to the odd blocks
is cancellable. Each pattern has the same number of extensions. -/
theorem pattern_count (S : Finset (Fin t)) :
    Nat.card {σ : Equiv.Perm (Fin t) // Cancellable (Pattern S σ)} =
      t.factorial / S.card.factorial * F S.card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := sum_fiberwise_of_maps_to (s := univ.filter fun σ => Cancellable (Pattern S σ))
    (t := winners S.card) (g := Pattern S) (fun _ h => mem_winners.mpr (mem_filter.mp h).2)
    (fun _ => (1:ℕ))
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  rw [← h, mul_comm]
  have hcnt : F S.card = #(winners S.card) := rfl
  rw [hcnt]
  refine Eq.trans (sum_congr rfl (g := fun _ => t.factorial / S.card.factorial) ?_) (by simp)
  intro p hp
  have he : {σ ∈ univ.filter (fun σ => Cancellable (Pattern S σ)) | Pattern S σ = p} =
      (univ.filter fun σ => Pattern S σ = p) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp (fun he => he.symm ▸ mem_winners.mp hp)
  rw [he, fiber_card]

section Intervals

variable (L : Fin N → Fin t) (onto : Function.Surjective L)

private def block (i : Fin t) : Finset (Fin N) := {x | L x = i}

private theorem block_nonempty (onto : Function.Surjective L) (i : Fin t) :
    (block L i).Nonempty := by
  obtain ⟨x, hx⟩ := onto i
  exact ⟨x, by simp [block, hx]⟩

private def first (i : Fin t) := (block L i).min' (block_nonempty L onto i)

private def last (i : Fin t) := (block L i).max' (block_nonempty L onto i)

private theorem first_val (i : Fin t) : L (first L onto i) = i :=
  (mem_filter.mp (min'_mem (block L i) _)).2

private theorem last_val (i : Fin t) : L (last L onto i) = i :=
  (mem_filter.mp (max'_mem (block L i) _)).2

private theorem bounds (x : Fin N) :
    first L onto (L x) ≤ x ∧ x ≤ last L onto (L x) := by
  have hx : x ∈ block L (L x) := by simp [block]
  exact ⟨min'_le _ _ hx, le_max' _ _ hx⟩

private theorem inside (mono : Monotone L) {x : Fin N} {i : Fin t}
    (hx : first L onto i ≤ x) (hx' : x ≤ last L onto i) : L x = i := by
  have h₁ := mono hx
  have h₂ := mono hx'
  rw [first_val L onto] at h₁
  rw [last_val L onto] at h₂
  exact h₂.antisymm h₁

private theorem block_size (mono : Monotone L) (i : Fin t) :
    #(block L i) = (last L onto i).val + 1 - (first L onto i).val := by
  rw [← Fin.card_Icc]
  apply congrArg Finset.card
  ext x
  simp only [block, mem_filter, mem_univ, true_and, mem_Icc]
  exact ⟨fun h => h ▸ bounds L onto x, fun h => inside L onto mono h.1 h.2⟩

variable [NeZero N]

/-- Mark alternate edges within each block, starting at its first entry. -/
private def alternate : Finset (Fin N) :=
  {x | x < last L onto (L x) ∧ (x.val - (first L onto (L x)).val) % 2 = 0}

private theorem alternate_spec (mono : Monotone L) {x : Fin N} (hx : x ∈ alternate L onto) :
    x.val + 1 < N ∧ L x = L (x+1) ∧ (x+1).val = x.val + 1 ∧
      ((x+1).val - (first L onto (L (x+1))).val) % 2 = 1 := by
  obtain ⟨ht, hp⟩ := (mem_filter.mp hx).2
  have hf := (bounds L onto x).1
  have hn : x.val + 1 < N := by omega
  have he := Fin.val_add_one_of_lt' hn
  have hl : L (x+1) = L x := inside L onto mono (by omega) (by omega)
  refine ⟨hn, hl.symm, he, ?_⟩
  rw [hl]
  omega

private theorem alternate_separated (mono : Monotone L) : Separated (alternate L onto) := by
  intro x hx he
  have h := (alternate_spec L onto mono hx).2.2.2
  exact (by omega : (1:ℕ) ≠ 0) (h.symm.trans (mem_filter.mp he).2.2)

private theorem survivor_even (mono : Monotone L) {x : Fin N}
    (hx : x ∈ residue (alternate L onto)) :
    (x.val - (first L onto (L x)).val) % 2 = 0 := by
  by_contra h
  have hf := (bounds L onto x).1
  have ht := (bounds L onto x).2
  let y : Fin N := ⟨x.val-1, by omega⟩
  have hy : y.val = x.val-1 := rfl
  have hxy : L y = L x := inside L onto mono (by omega) (by omega)
  have hem : y ∈ alternate L onto := by
    simp only [alternate, mem_filter, mem_univ, true_and, hxy]
    omega
  have he := (alternate_spec L onto mono hem).2.2.1
  exact (mem_sdiff.mp hx).2 (mem_union.mpr (.inr (mem_image.mpr ⟨y, hem, by omega⟩)))

private theorem survivor_iff (mono : Monotone L) (x : Fin N) :
    x ∈ residue (alternate L onto) ↔ x = last L onto (L x) ∧ Odd #(block L (L x)) := by
  rw [block_size L onto mono, Nat.odd_iff]
  obtain ⟨hf, ht⟩ := bounds L onto x
  constructor
  · intro hx
    have hp := survivor_even L onto mono hx
    have he : x = last L onto (L x) := by
      by_contra hn
      exact (mem_sdiff.mp hx).2 (mem_union.mpr (.inl (mem_filter.mpr
        ⟨mem_univ x, lt_of_le_of_ne ht hn, hp⟩)))
    exact ⟨he, by omega⟩
  · rintro ⟨he, hp⟩
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro h
    rcases mem_union.mp h with h | h
    · exact (mem_filter.mp h).2.1.ne he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    have := (alternate_spec L onto mono hy).2.2.2
    omega

private theorem survivors (S : Finset (Fin t)) (mono : Monotone L)
    (odd : ∀ i, Odd #{x | L x = i} ↔ i ∈ S) :
    ∃ e : Fin S.card ↪o Fin N, univ.map e.toEmbedding = residue (alternate L onto) ∧
      ∀ j, L (e j) = S.orderEmbOfFin rfl j := by
  let f := S.orderEmbOfFin rfl
  let g := fun i => last L onto (f i)
  have hL (i) : L (g i) = f i := last_val L onto _
  have hg : StrictMono g := by
    intro i j hij
    apply mono.reflect_lt
    rw [hL, hL]
    exact f.strictMono hij
  refine ⟨OrderEmbedding.ofStrictMono g hg, ?_, hL⟩
  ext x
  rw [survivor_iff L onto mono, block, odd, mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    change g i = last L onto (L (g i)) ∧ L (g i) ∈ S
    rw [hL]
    exact ⟨rfl, S.orderEmbOfFin_mem rfl i⟩
  · rintro ⟨hx, hmem⟩
    have hm : univ.map f.toEmbedding = S := map_orderEmbOfFin_univ S _
    rw [← hm] at hmem
    obtain ⟨i, hi, he⟩ := mem_map.mp hmem
    change f i = L x at he
    exact ⟨i, hi, (congrArg (last L onto) he).trans hx.symm⟩

end Intervals

private theorem preserves_pattern (w : Equiv.Perm (Fin N)) (L : Fin N → Fin t)
    (σ : Equiv.Perm (Fin t)) (S : Finset (Fin t)) (e : Fin S.card ↪o Fin N)
    (hl : ∀ j, L (e j) = S.orderEmbOfFin rfl j)
    (sep : ∀ i j, σ (L i) < σ (L j) → w i < w j) :
    Preserves (ranks (Pattern S σ)) (ranks w) e.toEmbedding univ := by
  have hf (x y) (h : Pattern S σ x < Pattern S σ y) : w (e x) < w (e y) := by
    apply sep
    rw [hl, hl]
    exact (Pattern_lt S σ x y).mp h
  have hv (x y) : Pattern S σ x < Pattern S σ y ↔ w (e x) < w (e y) := by
    refine ⟨hf _ _, fun h => ?_⟩
    rcases lt_trichotomy (Pattern S σ x) (Pattern S σ y) with h' | h' | h'
    · exact h'
    · exact (h.ne (congrArg (fun z => w (e z)) ((Pattern S σ).injective h'))).elim
    · exact (h.asymm (hf _ _ h')).elim
  intro i x _ y _ z _
  cases i
  · exact preserves_turn e x y z
  · change turn (Pattern S σ x).val (Pattern S σ y).val (Pattern S σ z).val ↔
      turn (w (e x)).val (w (e y)).val (w (e z)).val
    simp only [turn, ← Fin.lt_def, hv]

/-- Contract the runs of a rooted marking. The last entry of each odd run
remains, and the projected height order is precisely the restricted pattern. -/
theorem contract [NeZero N] (w : Equiv.Perm (Fin N)) (L : Fin N → Fin t)
    (σ : Equiv.Perm (Fin t)) (S : Finset (Fin t))
    (mono : Monotone L) (onto : Function.Surjective L)
    (odd : ∀ i, Odd #{x | L x = i} ↔ i ∈ S)
    (adj : ∀ i : Fin N, i.val+1 < N → L i = L (i+1) → i ∈ available w)
    (sep : ∀ i j, σ (L i) < σ (L j) → w i < w j) :
    Cancellable w ↔ Cancellable (Pattern S σ) := by
  have ha : alternate L onto ⊆ available w := by
    intro i hi
    have hi' := alternate_spec L onto mono hi
    exact adj i hi'.1 hi'.2.1
  obtain ⟨e, he, hl⟩ := survivors L onto S mono odd
  have hp := preserves_pattern w L σ S e hl sep
  rw [PetalMarks.contract (alternate_separated L onto mono) ha, ← he, card_map, card_univ,
    Fintype.card_fin, Cancellable]
  exact ⟨reflect_wins hp, map_wins hp⟩

section Extraction

variable [NeZero N] {L : Fin N → Fin t} {w : Equiv.Perm (Fin N)}

/-- Propagate a property over one linear subinterval of positions. -/
private theorem along {x y : Fin N} (hxy : x ≤ y) (P : Fin N → Prop)
    (hx : P x) (step : ∀ j, x ≤ j → j < y → P j → P (j+1)) : P y := by
  suffices ∀ m : ℕ, ∀ z : Fin N, z.val = m → x ≤ z → z ≤ y → P z from
    this _ _ rfl hxy le_rfl
  intro m
  induction m with
  | zero =>
    intro z hz h _
    rwa [show z = x by omega]
  | succ m ih =>
    intro z hz h he
    by_cases ex : z = x
    · rwa [ex]
    let j : Fin N := ⟨m, by omega⟩
    have hj : j.val = m := rfl
    have hj' := Fin.val_add_one_of_lt' (show j.val+1 < N by omega)
    rw [show z = j+1 by omega]
    exact step j (by omega) (by omega) (ih j rfl (by omega) (by omega))

/-- Height increments inside a marked linear block are exactly one in modulus. -/
private def Runs (w : Equiv.Perm (Fin N)) (L : Fin N → Fin t) : Prop :=
  ∀ i : Fin N, i.val+1 < N → L i = L (i+1) →
    (w i).val+1 = (w (i+1)).val ∨ (w (i+1)).val+1 = (w i).val

omit [NeZero N] in
private theorem same_label (mono : Monotone L) {x y j : Fin N}
    (he : L x = L y) (hx : x ≤ j) (hy : j ≤ y) : L j = L x :=
  (mono hy).trans_eq he.symm |>.antisymm (mono hx)

private theorem run_edge (mono : Monotone L) (adj : Runs w L) {x y j : Fin N}
    (he : L x = L y) (hx : x ≤ j) (hy : j < y) :
    (w j).val+1 = (w (j+1)).val ∨ (w (j+1)).val+1 = (w j).val := by
  have hn : j.val+1 < N := by omega
  have := Fin.val_add_one_of_lt' hn
  apply adj j hn
  exact (same_label mono he hx hy.le).trans (same_label mono he (by omega) (by omega)).symm

/-- A position outside a block has the same height comparison with every member. -/
private theorem outside (mono : Monotone L) (adj : Runs w L) {x y z : Fin N}
    (hxy : x ≤ y) (he : L x = L y) (hne : L x ≠ L z) :
    w x < w z ↔ w y < w z := by
  refine along hxy (fun j => w x < w z ↔ w j < w z) Iff.rfl ?_
  intro j hx hy ih
  have hn : w j ≠ w z :=
    w.injective.ne (fun e => hne ((same_label mono he hx hy.le).symm.trans (congrArg L e)))
  have := Fin.val_add_one_of_lt' (show j.val+1 < N by omega)
  have hm : w (j+1) ≠ w z :=
    w.injective.ne (fun e => hne ((same_label mono he (by omega) (by omega)).symm.trans
      (congrArg L e)))
  have := run_edge mono adj he hx hy
  exact ih.trans (by omega)

private theorem separate (mono : Monotone L) (onto : Function.Surjective L)
    (adj : Runs w L) : ∃ σ : Equiv.Perm (Fin t),
      ∀ i j, σ (L i) < σ (L j) → w i < w j := by
  let f := fun b => w (first L onto b)
  let σ := (Tuple.sort f).symm
  refine ⟨σ, ?_⟩
  intro i j h
  have hn : L i ≠ L j := fun e => h.ne (congrArg σ e)
  have he : f (L i) ≤ f (L j) := by
    simpa only [Function.comp_apply, σ, Equiv.apply_symm_apply] using
      Tuple.monotone_sort f h.le
  have hne : f (L i) ≠ f (L j) := by
    intro e
    have := congrArg L (w.injective e)
    rw [first_val L onto, first_val L onto] at this
    exact hn this
  apply (outside mono adj (bounds L onto i).1 (first_val L onto _)
    (by rwa [first_val L onto])).mp
  have he' := outside mono adj (bounds L onto j).1 (first_val L onto _)
    (z := first L onto (L i)) (by rwa [first_val L onto, first_val L onto, ne_comm])
  exact lt_of_le_of_ne (le_of_not_gt (mt he'.mpr ((lt_of_le_of_ne he hne).not_gt)))
    (w.injective.ne (fun e => hn (by rw [← first_val L onto (L i), e])))

private def down (w : Equiv.Perm (Fin N)) (L : Fin N → Fin t)
    (onto : Function.Surjective L) (b : Fin t) : Bool :=
  decide (first L onto b < last L onto b ∧ w (first L onto b + 1) < w (first L onto b))

private theorem direction (h : 3 ≤ N) (mono : Monotone L) (onto : Function.Surjective L)
    (adj : Runs w L) {b : Fin t} {x : Fin N}
    (hx : first L onto b ≤ x) (hx' : x < last L onto b) :
    w (x+1) < w x ↔ down w L onto b = true := by
  have hfl := (first_val L onto b).trans (last_val L onto b).symm
  refine along hx (fun j => w (j+1) < w j ↔ down w L onto b = true) ?_ ?_
  · simp [down, hx.trans_lt hx']
  intro j hj hj' ih
  have hv := Fin.val_add_one_of_lt' (show j.val + 1 < N by omega)
  have h₁ := run_edge mono adj hfl hj (hj'.trans hx')
  have h₂ := run_edge mono adj hfl (show first L onto b ≤ j+1 by omega) (by omega)
  have hne := w.injective.ne (twice_ne h j)
  exact Iff.trans (by omega) ih

private theorem orient (h : 3 ≤ N) (mono : Monotone L) (onto : Function.Surjective L)
    (adj : Runs w L) {x y : Fin N} (hxy : x < y) (he : L x = L y) :
    w y < w x ↔ down w L onto (L x) = true := by
  have hx := (bounds L onto x).1
  have hy := (bounds L onto y).2
  rw [← he] at hy
  suffices x < y → (w y < w x ↔ down w L onto (L x) = true) from this hxy
  refine along hxy.le (fun j => x < j → (w j < w x ↔ down w L onto (L x) = true))
    (by simp) ?_
  intro j hj hj' ih _
  have hd := direction h mono onto adj (hx.trans hj) (hj'.trans_le hy)
  rcases hj.eq_or_lt with rfl | hj
  · exact hd
  specialize ih hj
  have := run_edge mono adj he hj.le hj'
  exact (show w (j+1) < w x ↔ w (j+1) < w j from by
    have := ih.trans hd.symm
    omega).trans hd

private theorem singleton_orientation (w : Equiv.Perm (Fin N))
    (L : Fin N → Fin t) (onto : Function.Surjective L)
    (z : Fin t) (h : #{i | L i = z} = 1) : down w L onto z = false := by
  have he : first L onto z = last L onto z := by
    apply card_le_one.mp (show #(block L z) ≤ 1 from h.le)
    · exact min'_mem _ _
    · exact max'_mem _ _
  simp [down, he]

end Extraction

/-- A marking cut at unmarked edges in both orders yields one permutation
of the blocks and one orientation per nonsingleton block. -/
theorem extract [NeZero N] (h : 3 ≤ N) (w : Equiv.Perm (Fin N)) (L : Fin N → Fin t)
    (mono : Monotone L) (onto : Function.Surjective L)
    (adj : ∀ i : Fin N, i.val+1 < N → L i = L (i+1) →
      (w i).val+1 = (w (i+1)).val ∨ (w (i+1)).val+1 = (w i).val) :
    ∃ (σ : Equiv.Perm (Fin t)) (d : Fin t → Bool),
      (∀ i j, σ (L i) < σ (L j) → w i < w j) ∧
      (∀ i j, i < j → L i = L j → (w j < w i ↔ d (L i) = true)) ∧
      (∀ z, #{i | L i = z} = 1 → d z = false) := by
  obtain ⟨σ, hσ⟩ := separate mono onto (show Runs w L from adj)
  exact ⟨σ, down w L onto, hσ, fun _ _ hx he => orient h mono onto adj hx he,
    singleton_orientation w L onto⟩

end

end PetalPattern

