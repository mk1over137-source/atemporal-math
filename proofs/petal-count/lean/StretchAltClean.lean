/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import PetalInsert

/-!
# Orientations that prevent accidental adjacencies

A choice of orientations is clean if entries of different objects are never adjacent in both
orders. Clean insertions can be undone, and few bad blocks leave many clean orientations.
-/

namespace StretchAlt

open Finset PetalRepair PetalInsert PetalUpper

variable {d s n r : ℕ}

/-- Entries that are adjacent in both orders belong to the same object. -/
def Clean (C : Config d s n) (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool) : Prop :=
  ∀ x y, Adj (C.P.slot x) (C.P.slot y) →
    Adj (C.word π ε (C.P.slot x)) (C.word π ε (C.P.slot y)) → owner x = owner y

/-- Blocks with a neighbour in both orders. -/
def badBlocks (C : Config d s n) (π : Equiv.Perm (Fin d)) : Finset (Fin d) :=
  bad (C.P.place (Equiv.refl _)).frame (C.H.place C.residual).frame π

open Classical in
/-- Clean orientations for a given assignment. -/
noncomputable def cleanSet (C : Config d s n) (π : Equiv.Perm (Fin d)) : Finset (Fin d → Bool) :=
  univ.filter fun ε => Clean C π ε

/-! ### Orientations -/

private theorem owner_shuffle (C : Config d s n) (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (x : Entry d s) : owner (C.shuffle π ε x) = Equiv.sumCongr π C.residual (owner x) := by
  rcases x with ⟨i,b⟩ | j <;> rfl

/-- An entry next to a block lies directly after or directly before it. -/
private theorem beside (L : Layout d s n) {i : Fin d} {b : Bool} {y : Entry d s}
    (hy : owner y ≠ .inl i) (h : Adj (L.slot (.inl (i,b))) (L.slot y)) :
    (b = true ∧ (L.slot y).val = (L.slot (.inl (i,false))).val + 2) ∨
      (b = false ∧ (L.slot y).val + 1 = (L.slot (.inl (i,false))).val) := by
  have hn := L.next i
  have h₀ (c : Bool) : (L.slot y).val ≠ (L.slot (.inl (i,c))).val := fun e => by
    have := L.slot.injective (Fin.ext e)
    subst this
    exact hy rfl
  have h₁ := h₀ true
  have h₂ := h₀ false
  unfold Adj at h
  cases b
  · exact .inr ⟨rfl, by omega⟩
  · exact .inl ⟨rfl, by omega⟩

private theorem close (L : Layout d s n) {x y : Entry d s} (h : owner x = owner y) :
    (L.slot x).val ≤ (L.slot y).val + 1 := by
  rcases x with ⟨i,b⟩ | j <;> rcases y with ⟨k,c⟩ | l <;> simp only [owner, reduceCtorEq] at h
  · obtain rfl := Sum.inl.inj h
    have := L.next i
    cases b <;> cases c <;> omega
  · obtain rfl := Sum.inr.inj h
    omega

/-- Block i has an entry adjacent in both orders to an entry of another object. -/
private def Clash (C : Config d s n) (π : Equiv.Perm (Fin d)) (i : Fin d) (ε : Fin d → Bool) :
    Prop :=
  ∃ b y, owner y ≠ .inl i ∧ Adj (C.P.slot (.inl (i,b))) (C.P.slot y) ∧
    Adj (C.H.slot (.inl (π i, b ^^ ε i))) (C.H.slot (C.shuffle π ε y))

/-- A clash determines the orientation of the block. -/
private theorem clash_unique (C : Config d s n) {π : Equiv.Perm (Fin d)} {i : Fin d}
    {ε δ : Fin d → Bool} (h : Clash C π i ε) (h' : Clash C π i δ) : ε i = δ i := by
  obtain ⟨b, y, ho, hp, hh⟩ := h
  obtain ⟨c, z, ho', hp', hh'⟩ := h'
  have inj := (Equiv.sumCongr π C.residual).injective
  have hy : owner (C.shuffle π ε y) ≠ .inl (π i) := by
    rw [owner_shuffle]
    exact fun e => ho (inj e)
  have hz : owner (C.shuffle π δ z) ≠ .inl (π i) := by
    rw [owner_shuffle]
    exact fun e => ho' (inj e)
  have p₁ := beside C.P ho hp
  have p₂ := beside C.P ho' hp'
  have q₁ := beside C.H hy hh
  have q₂ := beside C.H hz hh'
  by_contra hne
  by_cases hb : b = c
  · subst c
    have e : y = z := C.P.slot.injective (Fin.ext (by
      rcases p₁ with p₁ | p₁ <;> rcases p₂ with p₂ | p₂ <;> first | omega | simp_all))
    subst z
    have ow : owner (C.shuffle π ε y) = owner (C.shuffle π δ y) := by
      rw [owner_shuffle, owner_shuffle]
    have c₁ := close C.H ow
    have c₂ := close C.H ow.symm
    rcases q₁ with q₁ | q₁ <;> rcases q₂ with q₂ | q₂ <;> try omega
    · exact hne (Bool.xor_right_inj.mp (q₁.1.trans q₂.1.symm))
    · exact hne (Bool.xor_right_inj.mp (q₁.1.trans q₂.1.symm))
  · have hs : (b ^^ ε i) = (c ^^ δ i) := by
      revert hb hne
      cases b <;> cases c <;> cases ε i <;> cases δ i <;> decide
    have e : C.shuffle π ε y = C.shuffle π δ z := C.H.slot.injective (Fin.ext (by
      rw [hs] at q₁
      rcases q₁ with q₁ | q₁ <;> rcases q₂ with q₂ | q₂ <;> first | omega | simp_all))
    have ow : owner y = owner z := by
      have := congrArg owner e
      rw [owner_shuffle, owner_shuffle] at this
      exact inj this
    have c₁ := close C.P ow
    have c₂ := close C.P ow.symm
    rcases p₁ with p₁ | p₁ <;> rcases p₂ with p₂ | p₂ <;>
      first | omega | exact hb (p₁.1.trans p₂.1.symm)

private theorem at_entry (L : Layout d s n) (x : Entry d s) :
    (L.place (Equiv.refl _)).holds (owner x) (L.slot x).val := by
  rcases x with ⟨i, b⟩ | j
  · cases b <;> simp [Placement.holds, Layout.place, Layout.left, Layout.right, owner, ← L.next]
  · simp [Placement.holds, Layout.place, Layout.left, Layout.right, owner]

private theorem at_height (C : Config d s n) (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (x : Entry d s) :
    (C.H.place C.residual).holds (assign π (owner x)) (C.H.slot (C.shuffle π ε x)).val := by
  rcases x with ⟨i,b⟩ | j
  · change (C.H.place C.residual).holds (.inl (π i))
      (C.H.slot (.inl (π i, b ^^ ε i))).val
    cases (b ^^ ε i) <;>
      simp [Placement.holds, Layout.place, Layout.left, Layout.right, ← C.H.next]
  · exact ⟨le_rfl, le_rfl⟩

private theorem clash_bad (C : Config d s n) {π : Equiv.Perm (Fin d)} {i : Fin d}
    {ε : Fin d → Bool} (h : Clash C π i ε) : i ∈ badBlocks C π := by
  obtain ⟨b, y, ho, hp, hh⟩ := h
  refine mem_filter.mpr ⟨mem_univ _, owner y, ?_, ?_⟩
  · exact (C.P.place (Equiv.refl _)).neighbour (Ne.symm ho)
      (at_entry C.P (.inl (i,b))) (at_entry C.P y) hp
  · exact (C.H.place C.residual).neighbour
      (fun e => ho ((assign π).injective e).symm) (at_height C π ε (.inl (i,b)))
      (at_height C π ε y) hh

/-- Each bad block forbids at most one of its two orientations. -/
theorem clean_card (C : Config d s n) (hb : C.Blocked) (π : Equiv.Perm (Fin d)) :
    2^d ≤ #(cleanSet C π) * 2^#(badBlocks C π) := by
  classical
  let K : Finset (Fin d) := univ.filter fun i => ∃ ε, Clash C π i ε
  have hf : ∀ i, ∃ f : Bool, ∀ ε, Clash C π i ε → ε i = f := by
    intro i
    by_cases h : ∃ ε, Clash C π i ε
    · obtain ⟨δ, hδ⟩ := h
      exact ⟨δ i, fun ε hε => clash_unique C hε hδ⟩
    · exact ⟨false, fun ε hε => (h ⟨ε, hε⟩).elim⟩
  choose f hf using hf
  let A := Fintype.piFinset fun i => if i ∈ K then {!f i} else (univ : Finset Bool)
  have noclash : ∀ ε ∈ A, ∀ i, ¬ Clash C π i ε := by
    intro ε hε i hi
    have h := Fintype.mem_piFinset.mp hε i
    rw [ite_eq_left (show i ∈ K from mem_filter.mpr ⟨mem_univ _, ε, hi⟩), mem_singleton,
      hf i ε hi] at h
    cases f i <;> simp at h
  have hA : A ⊆ cleanSet C π := by
    intro ε hε
    refine mem_filter.mpr ⟨mem_univ _, fun x y hp hh => ?_⟩
    rw [C.read, C.read] at hh
    by_contra hne
    rcases x with ⟨i,b⟩ | j
    · exact noclash ε hε i ⟨b, y, Ne.symm hne, hp, hh⟩
    · rcases y with ⟨i,b⟩ | k
      · exact noclash ε hε i ⟨b, .inr j, hne, hp.symm, hh.symm⟩
      · exact hb j k hp hh
  have hc : #A * 2^#K = 2^d := by
    have h₁ : #A = ∏ i, if i ∈ K then 1 else 2 := by
      rw [Fintype.card_piFinset]
      refine prod_congr rfl fun i _ => ?_
      split <;> simp
    have h₂ : 2^#K = ∏ i, if i ∈ K then 2 else 1 := by
      rw [prod_ite_mem]
      simp
    rw [h₁, h₂, ← prod_mul_distrib, prod_congr rfl (g := fun _ => 2)]
    · simp
    · intro i _
      split <;> rfl
  have hK : K ⊆ badBlocks C π := by
    intro i hi
    obtain ⟨ε, h⟩ := (mem_filter.mp hi).2
    exact clash_bad C h
  calc
    _ = #A * 2^#K := hc.symm
    _ ≤ _ := Nat.mul_le_mul (card_le_card hA) (Nat.pow_le_pow_right (by omega) (card_le_card hK))

/-! ### Recovering a clean insertion

The proofs are those of PetalInsert with a clean orientation in place of an assignment without
bad blocks. -/

section recover

variable {C : Config d s n} {π : Equiv.Perm (Fin d)} {ε : Fin d → Bool}

private theorem forced (hc : Clean C π ε) {a b : Fin n}
    (h : a.val + 1 = b.val) (hw : Adj (C.word π ε a) (C.word π ε b)) :
    ∃ i, a = C.P.slot (.inl (i, false)) ∧ b = C.P.slot (.inl (i, true)) := by
  obtain ⟨x, rfl⟩ := C.P.slot.surjective a
  obtain ⟨y, rfl⟩ := C.P.slot.surjective b
  have ho := hc x y (.inl h) hw
  rcases x with ⟨i,p⟩ | j <;> rcases y with ⟨l,q⟩ | k <;> simp [owner] at ho
  · subst l
    refine ⟨i, ?_⟩
    have := C.P.next i
    cases p <;> cases q <;> first | exact ⟨rfl, rfl⟩ | omega
  · subst k
    omega

private theorem positions (hc : Clean C π ε) :
    starts (C.word π ε) = Set.range (fun i => C.P.slot (.inl (i, false))) := by
  ext a
  constructor
  · rintro ⟨b, hab, hw⟩
    obtain ⟨i, hi, -⟩ := forced hc hab hw
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, C.P.next i, C.available π ε i⟩

private theorem height_of_pair (C : Config d s n) (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (i : Fin d) :
    let a := C.word π ε (C.P.slot (.inl (i, false)))
    let b := C.word π ε (C.P.slot (.inl (i, true)))
    min a b = C.H.slot (.inl (π i, false)) ∧ max a b = C.H.slot (.inl (π i, true)) := by
  dsimp only
  rw [C.read, C.read]
  let z (b : Bool) := C.H.slot (.inl (π i, b))
  have h : z false ≤ z true :=
    Fin.le_def.mpr (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (C.H.next (π i))))
  change min (z (false ^^ ε i)) (z (true ^^ ε i)) = z false ∧
    max (z (false ^^ ε i)) (z (true ^^ ε i)) = z true
  cases ε i
  · exact ⟨min_eq_left h, max_eq_right h⟩
  · exact ⟨min_eq_right h, max_eq_left h⟩

private theorem height_subset (hc : Clean C π ε) :
    starts (C.word π ε).symm ⊆ Set.range (fun i => C.H.slot (.inl (i, false))) := by
  rintro a ⟨b, h, hw⟩
  have mn : min a b = a := min_eq_left (by omega)
  have h' : Adj (C.word π ε ((C.word π ε).symm a))
      (C.word π ε ((C.word π ε).symm b)) := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Or.inl h
  rcases hw with hab | hba
  · obtain ⟨i, ha, hb'⟩ := forced hc hab h'
    have hi := (height_of_pair C π ε i).1
    rw [← ha, ← hb', Equiv.apply_symm_apply, Equiv.apply_symm_apply, mn] at hi
    exact ⟨π i, hi.symm⟩
  · obtain ⟨i, hb', ha⟩ := forced hc hba (Or.symm h')
    have hi := (height_of_pair C π ε i).1
    rw [← ha, ← hb', Equiv.apply_symm_apply, Equiv.apply_symm_apply, min_comm, mn] at hi
    exact ⟨π i, hi.symm⟩

private theorem heights (hc : Clean C π ε) :
    starts (C.word π ε).symm = Set.range (fun i => C.H.slot (.inl (i, false))) := by
  refine Set.Subset.antisymm (height_subset hc) (Set.range_subset_iff.mpr ?_)
  intro j
  obtain ⟨i, rfl⟩ := π.surjective j
  refine ⟨_, C.H.next _, ?_⟩
  have h := height_of_pair C π ε i
  dsimp only at h
  rw [← h.1, ← h.2]
  rcases le_total (C.word π ε (C.P.slot (.inl (i, false))))
      (C.word π ε (C.P.slot (.inl (i, true)))) with l | l
  · rw [min_eq_left l, max_eq_right l, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Or.inl (C.P.next _)
  · rw [min_eq_right l, max_eq_left l, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Or.inr (C.P.next _)

/-- The word determines a clean insertion completely. -/
theorem clean_recover (hc : Clean C π ε) {E : Config d s n} {σ : Equiv.Perm (Fin d)}
    {δ : Fin d → Bool} (hc' : Clean E σ δ) (h : C.word π ε = E.word σ δ) :
    C = E ∧ π = σ ∧ ε = δ := by
  have hp : C.P = E.P := C.P.determined (by rw [← positions hc, h, positions hc'])
  have hh : C.H = E.H := C.H.determined (by rw [← heights hc, h, heights hc'])
  have eq (x : Entry d s) : C.shuffle π ε x = E.shuffle σ δ x := by
    apply E.H.slot.injective
    rw [← hh, ← C.read, hp, h, E.read, hh]
  have hr : C.residual = E.residual := by
    apply Equiv.ext
    intro j
    exact Sum.inr.inj (eq (.inr j))
  have ha (i : Fin d) : (π i, ε i) = (σ i, δ i) := by
    have e : (π i, false ^^ ε i) = (σ i, false ^^ δ i) :=
      Sum.inl.inj (eq (.inl (i, false)))
    simpa using e
  refine ⟨?_, Equiv.ext fun i => congrArg Prod.fst (ha i),
    funext fun i => congrArg Prod.snd (ha i)⟩
  cases C
  cases E
  congr

private theorem disjoint_starts (L : Layout d s n) {w : Equiv.Perm (Fin n)}
    (hs : starts w = Set.range (fun i => L.slot (.inl (i, false)))) :
    DisjointStarts w d := by
  refine ⟨_, L.blocks, hs, ?_⟩
  intro i j h
  rw [L.next] at h
  cases L.slot.injective (Fin.ext h)

end recover

/-- A clean insertion into a timed word is a word of the next layer. -/
theorem clean_mem (C : Config d (2*r) (2*(r+d))) {π : Equiv.Perm (Fin d)} {ε : Fin d → Bool}
    (ht : Timed C.residual) (hc : Clean C π ε) : C.word π ε ∈ layerWords (r+d) d :=
  mem_layerWords.mpr ⟨C.timed π ε ht, disjoint_starts C.P (positions hc),
    disjoint_starts C.H (heights hc)⟩

/-- Clean insertions into timed words give different words of the next layer. -/
theorem count_clean (S : Finset (Config d (2*r) (2*(r+d)))) (h : ∀ C ∈ S, Timed C.residual) :
    ∑ C ∈ S, ∑ π : Equiv.Perm (Fin d), #(cleanSet C π) ≤ count (r+d) d := by
  classical
  let T := S.sigma fun C => (univ : Finset (Equiv.Perm (Fin d))).sigma fun π => cleanSet C π
  have hT : #T = ∑ C ∈ S, ∑ π : Equiv.Perm (Fin d), #(cleanSet C π) := by
    simp only [T, card_sigma]
  rw [← hT]
  refine card_le_card_of_injOn (fun x => x.1.word x.2.1 x.2.2) ?_ ?_
  · rintro ⟨C, π, ε⟩ hx
    have hx := mem_sigma.mp hx
    exact clean_mem C (h C hx.1) (mem_filter.mp (mem_sigma.mp hx.2).2).2
  · rintro ⟨C, π, ε⟩ hx ⟨E, σ, δ⟩ hy he
    have hx := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hx).2).2).2
    have hy := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hy).2).2).2
    obtain ⟨rfl, rfl, rfl⟩ := clean_recover hx hy he
    rfl

end StretchAlt
