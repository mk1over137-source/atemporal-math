/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import TriangleRank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace InfiniteRank

open Finset Matrix TriangleRank MeasureTheory

noncomputable section

section
variable {ι κ K : Type*} [Field K]

private theorem cols [Finite κ] (M : Matrix ι κ K) (n : ℕ) (h : n = M.rank) :
    ∃ c : Fin n → κ, (M.submatrix id c).rank = n := by
  classical
  obtain ⟨J, a, ha, hs, hi⟩ := exists_linearIndependent' K M.col
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofInjective a ha
  have hj : Fintype.card J = n := by
    rw [← finrank_span_eq_card hi, hs, finrank_span_range_col, ← h]
  let e := (Fintype.equivFinOfCardEq hj).symm
  refine ⟨a ∘ e, ?_⟩
  rw [← finrank_span_range_col, finrank_span_eq_card (show
    LinearIndependent K (M.submatrix id (a ∘ e)).col from hi.comp e e.injective),
    Fintype.card_fin]

private theorem rows [Finite ι] {n : ℕ} (M : Matrix ι (Fin n) K) (h : M.rank = n) :
    ∃ r : Fin n → ι, (M.submatrix r id).det ≠ 0 := by
  classical
  obtain ⟨J, a, ha, hs, hi⟩ := exists_linearIndependent' K M.row
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofInjective a ha
  have hj : Fintype.card J = n := by
    rw [← finrank_span_eq_card hi, hs, finrank_span_range_row, h]
  let e := (Fintype.equivFinOfCardEq hj).symm
  refine ⟨a ∘ e, ?_⟩
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
  exact hi.comp e e.injective

/-- An integer matrix cannot have larger rank modulo two than over the reals. -/
theorem rank_mod_two [Finite ι] [Finite κ] (M : Matrix ι κ ℤ) :
    (M.map (Int.castRingHom (ZMod 2))).rank ≤ (M.map (Int.castRingHom ℝ)).rank := by
  let f := Int.castRingHom (ZMod 2)
  let g := Int.castRingHom ℝ
  let n := (M.map f).rank
  obtain ⟨c, hc⟩ := cols (M.map f) n rfl
  obtain ⟨r, hr⟩ := rows _ hc
  rw [submatrix_submatrix, Function.id_comp, Function.comp_id, ← f.map_det_submatrix] at hr
  have hz : (M.submatrix r c).det ≠ 0 := by
    intro e
    exact hr (by rw [e, map_zero])
  have hg : ((M.map g).submatrix r c).det ≠ 0 := by
    rw [← g.map_det_submatrix]
    exact Int.cast_ne_zero.mpr hz
  have hh := rank_submatrix_le (M.map g) r c
  rw [rank_of_det_ne_zero hg, Fintype.card_fin] at hh
  exact hh

end

variable {α : Type*} {r : ℕ}

/-- Pointwise reduction of the integer linking table. -/
def reduced (L : Finset α → Finset α → ℤ) : Link α := fun T U => (L T U : ZMod 2)

/-- Each disjoint-vertex linking matrix has real rank at most the factor count. -/
theorem factor_rank (L : Finset α → Finset α → ℤ) (g h : Finset α → Fin r → ℝ)
    (expand : ∀ T U, #T = 3 → #U = 3 → Disjoint T U →
      (L T U : ℝ) = ∑ i, g T i * h U i)
    {U V : Finset α} (dis : Disjoint U V) :
    (Matrix.of fun a : Triangle U => fun b : Triangle V => (L a.val b.val : ℝ)).rank ≤ r := by
  classical
  have : Finite (Triangle V) :=
    Finite.of_injective (fun b : Triangle V =>
      (⟨b.val, mem_powerset.mpr b.property.2⟩ : ↥V.powerset))
      (fun _ _ e => Subtype.ext (congrArg (fun z : ↥V.powerset => z.val) e))
  let G := Matrix.of fun a : Triangle U => fun i => g a.val i
  let H := Matrix.of fun i => fun b : Triangle V => h b.val i
  have he : (Matrix.of fun a : Triangle U => fun b : Triangle V => (L a.val b.val : ℝ)) =
      G * H := by
    ext a b
    exact expand _ _ a.property.1 b.property.1
      (dis.mono a.property.2 b.property.2)
  rw [he]
  exact (rank_mul_le_left G H).trans (by simpa using rank_le_card_width G)

section
variable [DecidableEq α] [Fintype α]

/-- A real factor expansion of the disjoint-triangle links bounds the vertex count. -/
theorem factor_bound (L : Finset α → Finset α → ℤ) (g h : Finset α → Fin r → ℝ)
    (expand : ∀ T U, #T = 3 → #U = 3 → Disjoint T U →
      (L T U : ℝ) = ∑ i, g T i * h U i)
    (hl : Tetra (reduced L)) (hr : Tetra (flip (reduced L))) (cg : Parity (reduced L)) :
    Fintype.card α ≤ 12*r + 8 := by
  have hR : linkRank (reduced L) ≤ r := by
    unfold linkRank
    refine Finset.sup_le fun U _ => Finset.sup_le fun V _ => ?_
    split
    · next hd =>
      let M := Matrix.of fun a : Triangle U => fun b : Triangle V => L a.val b.val
      exact (rank_mod_two M).trans (factor_rank L g h expand hd)
    · exact Nat.zero_le _
  exact (rank_bound _ hl hr cg).trans (by omega)

/-- Each of the three directed edges has distinct endpoints in its triangle. -/
def Endpoints (edge : Finset α → Fin 3 → α × α) : Prop :=
  ∀ T, #T = 3 → ∀ j, (edge T j).1 ∈ T ∧ (edge T j).2 ∈ T ∧
    (edge T j).1 ≠ (edge T j).2

omit [Fintype α] [DecidableEq α] in
private theorem distinct_ends {edge : Finset α → Fin 3 → α × α} (he : Endpoints edge)
    {T U : Finset α} (ht : #T = 3) (hu : #U = 3) (hd : Disjoint T U) (j k : Fin 3) :
    [(edge T j).1, (edge T j).2, (edge U k).1, (edge U k).2].Nodup := by
  obtain ⟨h₁,h₂,h₃⟩ := he T ht j
  obtain ⟨h₄,h₅,h₆⟩ := he U hu k
  simp
  grind [Finset.disjoint_left]

omit [Fintype α] [DecidableEq α] in
private theorem collect (g h : Fin 3 → Fin r → ℝ) :
    (∑ j, ∑ k, ∑ i, g j i * h k i) =
      ∑ i, (∑ j, g j i) * (∑ k, h k i) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun i j => ∑ k, g j i * h k i)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The finite sample obstruction uses only a kernel expansion on four distinct indices. -/
theorem edge_bound (L : Finset α → Finset α → ℤ)
    (hl : Tetra (reduced L)) (hr : Tetra (flip (reduced L))) (cg : Parity (reduced L))
    (edge : Finset α → Fin 3 → α × α) (he : Endpoints edge)
    (K : α × α → α × α → ℝ)
    (chain : ∀ T U, #T = 3 → #U = 3 → Disjoint T U →
      (L T U : ℝ) = ∑ j, ∑ k, K (edge T j) (edge U k))
    (g h : α × α → Fin r → ℝ)
    (expand : ∀ e f, [e.1,e.2,f.1,f.2].Nodup → K e f = ∑ i, g e i * h f i) :
    Fintype.card α ≤ 12*r + 8 := by
  apply factor_bound L (fun T i => ∑ j, g (edge T j) i) (fun U i => ∑ k, h (edge U k) i)
    _ hl hr cg
  intro T U ht hu hd
  rw [chain T U ht hu hd, ← collect (fun j => g (edge T j)) (fun k => h (edge U k))]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    expand _ _ (distinct_ends he ht hu hd j k)

end

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem restrict_reorder [Fintype α] {ι : Type*} [Fintype ι]
    (s : α → Prop) [DecidablePred s] (u : ι ≃ Subtype s) :
    MeasurePreserving (fun (x : α → X) j => x (u j)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  have h₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : α => μ) s
  have h₂ := measurePreserving_fst.comp h₁
  have h₃ := (measurePreserving_piCongrLeft (fun _ : Subtype s => μ) u).symm
  exact h₃.comp h₂

/-- Selecting any injectively indexed subfamily preserves the iid product law. -/
theorem select [Fintype α] {ι : Type*} [Fintype ι]
    (e : ι → α) (he : Function.Injective e) :
    MeasurePreserving (fun x : α → X => x ∘ e) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  classical
  exact restrict_reorder μ (fun a => a ∈ Set.range e) (Equiv.ofInjective e he)

private theorem quad [Fintype α] (e f : α × α)
    (he : [e.1,e.2,f.1,f.2].Nodup) :
    MeasurePreserving (fun x : α → X => ((x e.1, x e.2), (x f.1, x f.2)))
      (Measure.pi fun _ => μ) ((μ.prod μ).prod (μ.prod μ)) := by
  let i : Fin 2 ⊕ Fin 2 → α := Sum.elim ![e.1,e.2] ![f.1,f.2]
  have hi : Function.Injective i := by
    simp at he
    intro a b h
    rcases a with a | a <;> rcases b with b | b <;>
      fin_cases a <;> fin_cases b <;> simp [i] at h ⊢ <;> grind
  let h₁ := select μ i hi
  let h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => μ)
  let h₃ := measurePreserving_finTwoArrow μ
  exact (h₃.prod h₃).comp (h₂.comp h₁)

private theorem simultaneous [Fintype α] (P : X × X → X × X → Prop)
    (h : ∀ᵐ z ∂(μ.prod μ).prod (μ.prod μ), P z.1 z.2) :
    ∀ᵐ x ∂Measure.pi (fun _ : α => μ), ∀ e f : α × α,
      [e.1,e.2,f.1,f.2].Nodup → P (x e.1, x e.2) (x f.1, x f.2) := by
  apply ae_all_iff.mpr
  intro e
  apply ae_all_iff.mpr
  intro f
  by_cases he : [e.1,e.2,f.1,f.2].Nodup
  · exact ((quad μ e f he).quasiMeasurePreserving.ae h).mono fun _ hx _ => hx
  · exact ae_of_all _ fun _ hx => (he hx).elim

/-- Geometric data needed at a finite list of sample vertices. The chain identity uses
the three directed sides on each triangle. -/
def Sample {n : ℕ} (K : X × X → X × X → ℝ) (x : Fin n → X) : Prop :=
  ∃ (L : Finset (Fin n) → Finset (Fin n) → ℤ)
    (edge : Finset (Fin n) → Fin 3 → Fin n × Fin n),
    Tetra (reduced L) ∧ Tetra (flip (reduced L)) ∧ Parity (reduced L) ∧ Endpoints edge ∧
    ∀ T U, #T = 3 → #U = 3 → Disjoint T U →
      (L T U : ℝ) = ∑ j, ∑ k, K (x (edge T j).1, x (edge T j).2)
        (x (edge U k).1, x (edge U k).2)

/-- A kernel with the geometric sample identities has no finite product expansion
even up to almost everywhere equality. -/
theorem no_expansion (K : X × X → X × X → ℝ)
    (sample : ∀ᵐ x ∂Measure.pi (fun _ : Fin (12*r + 9) => μ), Sample K x)
    (g h : X × X → Fin r → ℝ) :
    ¬ (∀ᵐ z ∂(μ.prod μ).prod (μ.prod μ), K z.1 z.2 = ∑ i, g z.1 i * h z.2 i) := by
  intro eq
  let n := 12*r + 9
  have all := simultaneous (α := Fin n) μ
    (fun e f => K e f = ∑ i, g e i * h f i) eq
  obtain ⟨x, ⟨L, edge, hl, hr, cg, he, chain⟩, hx⟩ := (sample.and all).exists
  have b := edge_bound L hl hr cg edge he
    (fun e f => K (x e.1, x e.2) (x f.1, x f.2)) chain
    (fun e => g (x e.1, x e.2)) (fun f => h (x f.1, x f.2)) hx
  rw [Fintype.card_fin] at b
  omega

/-- The two components of the auxiliary point close the two directed edges. -/
def average (J : X × X → X × X → X × X → ℝ) (e f : X × X) : ℝ :=
  ∫ z, J e f z ∂μ.prod μ

private theorem average_nine (F : Fin 3 → Fin 3 → X × X → ℝ) (v : ℝ)
    (hi : ∀ j k, Integrable (F j k) (μ.prod μ))
    (hc : ∀ᵐ z ∂μ.prod μ, (∑ j, ∑ k, F j k z) = v) :
    v = ∑ j, ∑ k, ∫ z, F j k z ∂μ.prod μ := by
  rw [← integral_eq_const hc]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun k _ => hi j k)

/-- It suffices to supply the geometric chain identity before integration.
The same two auxiliary points are used in all nine terms. -/
theorem sample_of_chain {n : ℕ} (J : X × X → X × X → X × X → ℝ) (x : Fin n → X)
    (L : Finset (Fin n) → Finset (Fin n) → ℤ)
    (edge : Finset (Fin n) → Fin 3 → Fin n × Fin n)
    (hl : Tetra (reduced L)) (hr : Tetra (flip (reduced L))) (cg : Parity (reduced L))
    (he : Endpoints edge)
    (hc : ∀ T U, #T = 3 → #U = 3 → Disjoint T U →
      let F := fun j k => J (x (edge T j).1, x (edge T j).2) (x (edge U k).1, x (edge U k).2)
      (∀ j k, Integrable (F j k) (μ.prod μ)) ∧
      (∀ᵐ z ∂μ.prod μ, (∑ j, ∑ k, F j k z) = (L T U : ℝ))) :
    Sample (average μ J) x := by
  refine ⟨L, edge, hl, hr, cg, he, ?_⟩
  intro T U ht hu hd
  obtain ⟨hi, h⟩ := hc T U ht hu hd
  exact average_nine μ _ _ hi h

end

end InfiniteRank
