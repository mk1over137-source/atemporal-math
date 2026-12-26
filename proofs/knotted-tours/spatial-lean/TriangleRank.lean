/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

namespace TriangleRank

open Finset Matrix

noncomputable section

variable {α : Type*}

/-- A table of mod-two linking numbers. Only disjoint triangles will be consulted. -/
abbrev Link (α : Type*) := Finset α → Finset α → ZMod 2

/-- The matrix on an arbitrary pair of finite families. -/
def table {ι κ : Type*} (L : Link α) (A : ι → Finset α) (B : κ → Finset α) :
    Matrix ι κ (ZMod 2) := Matrix.of fun i j => L (A i) (B j)

variable {L : Link α} {q : ℕ}
section
variable [DecidableEq α]

/-- Triangles whose vertices are in a given set. -/
abbrev Triangle (U : Finset α) := {T : Finset α // #T = 3 ∧ T ⊆ U}

variable [Fintype α]

/-- The maximum over all disjoint row and column vertex sets. -/
def linkRank (L : Link α) : ℕ :=
  univ.sup fun U : Finset α =>
    univ.sup fun V : Finset α =>
      if Disjoint U V then
        (table L (fun t : Triangle U => t.val) (fun u : Triangle V => u.val)).rank
      else 0

private def minor (L : Link α) (q : ℕ) : Prop :=
  ∃ A B : Fin q → Finset α, (∀ i, #(A i) = 3) ∧ (∀ i, #(B i) = 3) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧ (table L A B).det ≠ 0

private theorem table_le (L : Link α) {U V : Finset α} (huv : Disjoint U V) :
    (table L (fun t : Triangle U => t.val) (fun u : Triangle V => u.val)).rank ≤
      linkRank L := by
  unfold linkRank
  refine le_trans ?_ (le_sup (mem_univ U))
  refine le_trans ?_ (le_sup (mem_univ V))
  rw [ite_eq_left huv]

private theorem minor_le_rank (h : minor L q) : q ≤ linkRank L := by
  obtain ⟨A, B, ha, hb, hd, hm⟩ := h
  let U := univ.biUnion A
  let V := univ.biUnion B
  have huv : Disjoint U V := by
    simp only [U, V, disjoint_biUnion_left, disjoint_biUnion_right]
    exact fun j _ i _ => hd i j
  let r : Fin q → Triangle U := fun i =>
    ⟨A i, ha i, subset_biUnion_of_mem A (mem_univ i)⟩
  let c : Fin q → Triangle V := fun j =>
    ⟨B j, hb j, subset_biUnion_of_mem B (mem_univ j)⟩
  have eq : (table L A B).rank = q := by
    rw [rank_of_det_ne_zero hm, Fintype.card_fin]
  have e : table L A B =
      (table L (fun t : Triangle U => t.val) (fun u : Triangle V => u.val)).submatrix r c := rfl
  rw [e] at eq
  exact eq.ge.trans ((rank_submatrix_le _ r c).trans (table_le L huv))

private theorem maximal_minor (L : Link α) :
    ∃ q, minor L q ∧ ¬minor L (q + 1) := by
  classical
  have zero : minor L 0 := by
    refine ⟨Fin.elim0, Fin.elim0, (fun i => i.elim0), (fun i => i.elim0),
      (fun i => i.elim0), ?_⟩
    rw [det_isEmpty]
    exact one_ne_zero
  refine ⟨Nat.findGreatest (minor L) (linkRank L),
    Nat.findGreatest_spec (Nat.zero_le _) zero, ?_⟩
  exact fun h => Nat.not_succ_le_self _ (Nat.le_findGreatest (minor_le_rank h) h)

end

variable {A B : Fin q → Finset α}

private theorem extend {T U : Finset α} (ha : ∀ i, #(A i) = 3) (hb : ∀ i, #(B i) = 3)
    (hd : ∀ i j, Disjoint (A i) (B j)) (ht : #T = 3) (hu : #U = 3)
    (htb : ∀ j, Disjoint T (B j)) (hau : ∀ i, Disjoint (A i) U) (htu : Disjoint T U)
    (h : (fromBlocks (table L A B) (table L A (fun _ : Fin 1 => U))
      (table L (fun _ : Fin 1 => T) B) (table L (fun _ : Fin 1 => T)
        (fun _ : Fin 1 => U))).det ≠ 0) : minor L (q + 1) := by
  let e : Fin q ⊕ Fin 1 ≃ Fin (q + 1) := finSumFinEquiv
  let r := Sum.elim A (fun _ : Fin 1 => T)
  let c := Sum.elim B (fun _ : Fin 1 => U)
  refine ⟨r ∘ e.symm, c ∘ e.symm, ?_, ?_, ?_, ?_⟩
  · intro i
    change #(r (e.symm i)) = 3
    cases e.symm i with
    | inl u => exact ha u
    | inr _ => exact ht
  · intro j
    change #(c (e.symm j)) = 3
    cases e.symm j with
    | inl v => exact hb v
    | inr _ => exact hu
  · intro i j
    change Disjoint (r (e.symm i)) (c (e.symm j))
    cases e.symm i with
    | inl u =>
      cases e.symm j with
      | inl v => exact hd u v
      | inr _ => exact hau u
    | inr _ =>
      cases e.symm j with
      | inl v => exact htb v
      | inr _ => exact htu
  · change (reindex e e (table L r c)).det ≠ 0
    rw [det_reindex_self]
    have he : table L r c = fromBlocks (table L A B) (table L A (fun _ : Fin 1 => U))
        (table L (fun _ : Fin 1 => T) B) (table L (fun _ : Fin 1 => T)
          (fun _ : Fin 1 => U)) := by
      ext i j
      cases i <;> cases j <;> rfl
    rwa [he]

private def approx (L : Link α) (A B : Fin q → Finset α) (T U : Finset α) : ZMod 2 :=
  (table L (fun _ : Fin 1 => T) B * (table L A B)⁻¹ * table L A (fun _ : Fin 1 => U)) 0 0

private theorem schur (ha : ∀ i, #(A i) = 3) (hb : ∀ i, #(B i) = 3)
    (hd : ∀ i j, Disjoint (A i) (B j)) (hm : (table L A B).det ≠ 0)
    (hmax : ¬minor L (q+1)) {T U : Finset α} (ht : #T = 3) (hu : #U = 3)
    (htb : ∀ j, Disjoint T (B j)) (hau : ∀ i, Disjoint (A i) U) (htu : Disjoint T U) :
    L T U = approx L A B T U := by
  let _ : Invertible (table L A B) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hm)
  by_contra bad
  apply hmax
  apply extend ha hb hd ht hu htb hau htu
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_fin_one, Matrix.sub_apply]
  exact mul_ne_zero hm (sub_ne_zero.mpr bad)

private def Completes (L : Link α) (A B : Fin q → Finset α) (S : Finset α) : Prop :=
  ∀ T U : Finset α, #T = 3 → #U = 3 → T ⊆ S → U ⊆ S → Disjoint T U →
    L T U = approx L A B T U

private theorem complete_remaining [DecidableEq α] [Fintype α]
    (ha : ∀ i, #(A i) = 3) (hb : ∀ i, #(B i) = 3)
    (hd : ∀ i j, Disjoint (A i) (B j)) (hm : (table L A B).det ≠ 0)
    (hmax : ¬minor L (q+1)) :
    ∃ S : Finset α, Fintype.card α ≤ #S + 6*q ∧ Completes L A B S := by
  let W := univ.biUnion A ∪ univ.biUnion B
  have hW : #W ≤ 6*q := by
    have h := (card_union_le (univ.biUnion A) (univ.biUnion B)).trans
      (Nat.add_le_add card_biUnion_le card_biUnion_le)
    simp only [ha, hb, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    unfold W
    omega
  refine ⟨Wᶜ, ?_, ?_⟩
  · rw [card_compl]
    omega
  intro T U ht hu htS huS htu
  apply schur ha hb hd hm hmax ht hu _ _ htu
  · intro j
    exact disjoint_left.mpr fun _ hx hy =>
      mem_compl.mp (htS hx) (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j, hy⟩))
  · intro i
    exact disjoint_left.mpr fun _ hx hy =>
      mem_compl.mp (huS hy) (mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, hx⟩))

section
variable {X : Type*} [Fintype X]

private theorem rank_add (M N : Matrix X X (ZMod 2)) :
    (M + N).rank ≤ M.rank + N.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin M, ← finrank_range_mulVecLin N,
    mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem rank_pair {M : Matrix X X (ZMod 2)} (h : M.rank ≤ q) :
    (M + Mᵀ).rank ≤ 2*q := by
  have he := rank_add M Mᵀ
  rw [Matrix.rank_transpose] at he
  omega

private theorem rank_approx (L : Link α) (A B : Fin q → Finset α)
    (f g : X → Finset α) :
    (table (approx L A B) f g).rank ≤ q := by
  have h : table (approx L A B) f g = table L f B * (table L A B)⁻¹ * table L A g := by
    ext i j
    simp only [table, approx, Matrix.mul_apply, Matrix.of_apply]
  rw [h]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans
    (by simpa using rank_le_card_width (table L f B)))

private theorem bound_indices (M N P : Matrix X X (ZMod 2)) (u : X → ZMod 2)
    (hM : M.rank ≤ q) (hN : N.rank ≤ q) (hP : P.rank ≤ q)
    (h : ∀ x y, x ≠ y → (M x y + M y x) + (N x y + N y x) +
      (P x y + P y x) + (u x + u y) = 1) :
    Fintype.card X ≤ 6*q + 3 := by
  classical
  let w : X → ZMod 2 := fun _ => 1
  let C := M + Mᵀ + (N + Nᵀ) + (P + Pᵀ)
  let D := vecMulVec u w + vecMulVec w u
  have eq : C + D + vecMulVec w w = 1 := by
    ext x y
    simp only [C, D, w, Matrix.add_apply, Matrix.transpose_apply, vecMulVec_apply,
      mul_one, one_mul]
    by_cases e : x = y
    · subst x
      simp [CharTwo.add_self_eq_zero]
    · rw [h x y e, CharTwo.add_self_eq_zero, Matrix.one_apply_ne e]
  have c : C.rank ≤ 2*q + 2*q + 2*q :=
    (rank_add _ _).trans (Nat.add_le_add
      ((rank_add _ _).trans (Nat.add_le_add (rank_pair hM) (rank_pair hN))) (rank_pair hP))
  have d : D.rank ≤ 1 + 1 :=
    (rank_add _ _).trans (Nat.add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _))
  have b := (rank_add (C + D) (vecMulVec w w)).trans
    (Nat.add_le_add ((rank_add _ _).trans (Nat.add_le_add c d)) (rank_vecMulVec_le _ _))
  rw [eq, rank_one] at b
  omega

end

variable [DecidableEq α]

/-- The four faces of a tetrahedron sum to zero modulo two.
The opposite triangle uses three disjoint vertices. -/
def Tetra (L : Link α) : Prop :=
  ∀ i p x y a b c : α, [i,p,x,y,a,b,c].Nodup →
    L {i,p,x} {a,b,c} + L {i,p,y} {a,b,c} = L {i,x,y} {a,b,c} + L {p,x,y} {a,b,c}

/-- Conway–Gordon parity on six distinct vertices, with the ten unordered
partitions into two triangles written out. -/
def Parity (L : Link α) : Prop :=
  ∀ a b c d x y : α, [a,b,c,d,x,y].Nodup →
    (L {a,b,x} {c,d,y} + L {a,b,y} {c,d,x}) +
    (L {a,c,x} {b,d,y} + L {a,c,y} {b,d,x}) +
    (L {a,d,x} {b,c,y} + L {a,d,y} {b,c,x}) +
    (L {a,x,y} {b,c,d} + L {b,x,y} {a,c,d} + L {c,x,y} {a,b,d} +
      L {d,x,y} {a,b,c}) = 1

private def offset (L : Link α) (a b c d p x : α) : ZMod 2 :=
  L {a,p,x} {b,c,d} + L {b,p,x} {a,c,d} + L {c,p,x} {a,b,d} + L {d,p,x} {a,b,c}

private theorem offset_pair (hl : Tetra L) (hr : Tetra (flip L)) {a b c d p x y : α}
    (h : [a,b,c,d,p,x,y].Nodup) :
    offset L a b c d p x + offset L a b c d p y =
    L {a,x,y} {b,c,d} + L {b,x,y} {a,c,d} + L {c,x,y} {a,b,d} +
      L {d,x,y} {a,b,c} := by
  simp at h
  have h₁ := hl a p x y b c d (by simp; grind)
  have h₂ := hl b p x y a c d (by simp; grind)
  have h₃ := hl c p x y a b d (by simp; grind)
  have h₄ := hl d p x y a b c (by simp; grind)
  have h₅ := hr a b c d p x y (by simp; grind)
  have hz : L {p,x,y} {a,b,c} + L {p,x,y} {a,b,d} + (L {p,x,y} {a,c,d} +
      L {p,x,y} {b,c,d}) = 0 := by
    change L {p,x,y} {a,b,c} + L {p,x,y} {a,b,d} = _ at h₅
    rw [h₅]
    exact CharTwo.add_self_eq_zero _
  unfold offset
  linear_combination h₁ + h₂ + h₃ + h₄ + hz

variable {S : Finset α}

private theorem off_diag (hC : Completes L A B S) {a b c d x y : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (h : [a,b,c,d,x,y].Nodup) :
    approx L A B {a,b,x} {c,d,y} = L {a,b,x} {c,d,y} := by
  simp at h
  symm
  apply hC
  · rw [card_insert_of_notMem (by simp; grind), card_insert_of_notMem (by simp; grind)]
    simp
  · rw [card_insert_of_notMem (by simp; grind), card_insert_of_notMem (by simp; grind)]
    simp
  · simp [insert_subset_iff, ha, hb, hx]
  · simp [insert_subset_iff, hc, hd, hy]
  · simp; grind

private theorem total (hl : Tetra L) (hr : Tetra (flip L)) (cg : Parity L)
    (hC : Completes L A B S) {a b c d p x y : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (h : [a,b,c,d,p,x,y].Nodup) :
    (approx L A B {a,b,x} {c,d,y} + approx L A B {a,b,y} {c,d,x}) +
    (approx L A B {a,c,x} {b,d,y} + approx L A B {a,c,y} {b,d,x}) +
    (approx L A B {a,d,x} {b,c,y} + approx L A B {a,d,y} {b,c,x}) +
    (offset L a b c d p x + offset L a b c d p y) = 1 := by
  rw [offset_pair hl hr h]
  simp at h
  rw [off_diag hC ha hb hc hd hx hy (by simp; grind),
    off_diag hC ha hb hc hd hy hx (by simp; grind),
    off_diag hC ha hc hb hd hx hy (by simp; grind),
    off_diag hC ha hc hb hd hy hx (by simp; grind),
    off_diag hC ha hd hb hc hx hy (by simp; grind),
    off_diag hC ha hd hb hc hy hx (by simp; grind)]
  apply cg
  simp
  grind

private theorem remove_vertex (h : 0 < #S) :
    ∃ a X, a ∉ X ∧ #S = #X + 1 ∧ S = insert a X := by
  obtain ⟨a, ha⟩ := card_pos.mp h
  exact ⟨a, S.erase a, notMem_erase _ _, by rw [card_erase_of_mem ha]; omega,
    (insert_erase ha).symm⟩

private theorem reserve (h : 5 ≤ #S) :
    ∃ (a b c d p : α) (X : Finset α), #S = #X + 5 ∧
    a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ X ⊆ S ∧
    ∀ x y : X, x ≠ y → [a,b,c,d,p,x.val,y.val].Nodup := by
  obtain ⟨a, S₁, ha, na, ea⟩ := remove_vertex (S := S) (by omega)
  obtain ⟨b, S₂, hb, nb, eb⟩ := remove_vertex (S := S₁) (by omega)
  obtain ⟨c, S₃, hc, nc, ec⟩ := remove_vertex (S := S₂) (by omega)
  obtain ⟨d, S₄, hd, nd, ed⟩ := remove_vertex (S := S₃) (by omega)
  obtain ⟨p, X, hp, np, ep⟩ := remove_vertex (S := S₄) (by omega)
  refine ⟨a, b, c, d, p, X, by omega, ?_⟩
  subst S S₁ S₂ S₃ S₄
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x y hxy
    have hx := x.property
    have hy := y.property
    have hne : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
    simp at ha hb hc hd ⊢
    grind

private theorem remaining_bound (hl : Tetra L) (hr : Tetra (flip L)) (cg : Parity L)
    (hC : Completes L A B S) : #S ≤ 6*q + 8 := by
  by_cases h : 5 ≤ #S
  · obtain ⟨a, b, c, d, p, X, hn, ha, hb, hc, hd, hs, hnop⟩ := reserve h
    let f (v w : α) (x : X) : Finset α := {v,w,x.val}
    have bnd := bound_indices _ _ _ (fun x : X => offset L a b c d p x.val)
      (rank_approx L A B (f a b) (f c d))
      (rank_approx L A B (f a c) (f b d))
      (rank_approx L A B (f a d) (f b c))
      (fun x y he => total hl hr cg hC ha hb hc hd (hs x.property) (hs y.property)
        (hnop x y he))
    rw [Fintype.card_coe] at bnd
    omega
  · omega

/-- The triangle rank bound. The inputs are Conway–Gordon parity and the tetrahedral
face relation in each argument. All three hypotheses concern disjoint triangles only. -/
theorem rank_bound [Fintype α] (L : Link α)
    (hl : Tetra L) (hr : Tetra (flip L)) (cg : Parity L) :
    Fintype.card α ≤ 12*linkRank L + 8 := by
  obtain ⟨q, h, hmax⟩ := maximal_minor L
  have hq := minor_le_rank h
  obtain ⟨A, B, ha, hb, hd, hm⟩ := h
  obtain ⟨S, hS, hC⟩ := complete_remaining ha hb hd hm hmax
  have := remaining_bound hl hr cg hC
  omega

end

end TriangleRank
