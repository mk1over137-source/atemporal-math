module

public import FccMeshParent

/-! P24–25. A fixed simplex admits one bound for all oriented chords.
Only actual unit edges of its parent carry coefficients. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Fcc

/-- A local formula for every chord parallel to a prescribed unit direction. -/
def chordBound (K : ℝ) (S : Finset Point) : Prop :=
  ∀ n : Point, ‖n‖ = 1 → ∃ (E : Finset Edge) (c : Edge → ℝ),
    (∀ e ∈ E, unitBond e ∧ ∀ a ∈ e, ∀ z ∈ convexHull ℝ (S : Set Point),
      dist a z ≤ Real.sqrt 2) ∧
    (∑ e ∈ E, |c e|) ≤ K ∧
    ∀ (w : Point → Point) (x : Point), x ∈ convexHull ℝ (S : Set Point) →
      ∀ y ∈ convexHull ℝ (S : Set Point), ∀ l : ℝ, x - y = l • n →
        inner ℝ n (meshMap w x - meshMap w y) = l * ∑ e ∈ E, c e * edgeForm w e

private def nodeOperator : (Point → Point) →ₗ[ℝ] (Point → Point) where
  toFun := nodeField
  map_add' w u := by
    funext x
    simp only [Pi.add_apply, nodeField, sum_add_distrib, smul_add]
    split <;> rfl
  map_smul' a w := by
    funext x
    simp only [Pi.smul_apply, nodeField, RingHom.id_apply, ← smul_sum]
    split
    · rfl
    exact smul_comm _ _ _

private theorem parentAffine {P S : Finset Point} (hs : meshSimplex S)
    (ht : ∀ y ∈ S, y ∈ P ∨ y ∉ lattice ∧ P = crossCell y) (hl : (P : Set Point) ⊆ lattice)
    (w : Point → Point) (a : Point) (A : Point →ₗ[ℝ] Point)
    (ha : ∀ x ∈ P, w x = a + A x) (y : Point) (hy : y ∈ S) :
    nodeField w y = a + A y := by
  rcases ht y hy with hp | ⟨ho, rfl⟩
  · rw [nodeField, ite_eq_left (hl hp), ha y hp]
  have hc := hs.2.1 hy
  have hw : ∑ z ∈ crossCell y, (6 : ℝ)⁻¹ = 1 := by
    rw [sum_const, (crossSpec hc ho).1, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  have he := affineOnHull _ a A w ha _ hw
  rw [← smul_sum, ← smul_sum, crossMean hc ho] at he
  rw [nodeField, ite_eq_right ho, he]

private theorem parentEdges {S P : Finset Point} (hs : meshSimplex S)
    (hp : unitCell P) (hl : (P : Set Point) ⊆ lattice)
    (ht : ∀ y ∈ S, y ∈ P ∨ y ∉ lattice ∧ P = crossCell y) :
    ∃ E : Finset Edge, (∀ i ∈ P, ∀ j ∈ P, dist i j = 1 → s(i, j) ∈ E) ∧
      ∀ e ∈ E, unitBond e ∧ ∀ a ∈ e, ∀ z ∈ convexHull ℝ (S : Set Point),
        dist a z ≤ Real.sqrt 2 := by
  let pairs := (P ×ˢ P).filter fun e => dist e.1 e.2 = 1
  refine ⟨pairs.image (fun p => s(p.1, p.2)), ?_, ?_⟩
  · intro i hi j hj hd
    exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hd⟩, rfl⟩
  intro e he
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp he
  obtain ⟨hij, hd⟩ := mem_filter.mp hij
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  refine ⟨⟨i, hl hi, j, hl hj, by rw [← dist_eq_norm, dist_comm]; exact hd, rfl⟩, ?_⟩
  intro a ha
  apply parentNear hp hs ht
  exact (Sym2.mem_iff.mp ha).elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ hj)

/-- A single K suffices for every direction and field in this simplex. -/
theorem simplexChord {S : Finset Point} (hs : meshSimplex S) : ∃ K, chordBound K S := by
  obtain ⟨P, hp, hl, ht⟩ := meshParent hs
  obtain ⟨E, he, hn⟩ := parentEdges hs hp hl ht
  let D := (simplexSlope (meshFull hs)).comp nodeOperator
  have ha (w : Point → Point) (a : Point) (A : Point →ₗ[ℝ] Point)
      (_ : ∀ z, inner ℝ z (A z) = 0) (hw : ∀ x ∈ P, w x = a + A x) : D w = A :=
    simplexGradient (meshFull hs) _ a A (parentAffine hs ht hl w a A hw)
  obtain ⟨K, c, _, hmass, hc⟩ := cellDirections P hp E he D ha
  refine ⟨K, ?_⟩
  intro n hnorm
  let b (e : Edge) := if he : e ∈ E then c n ⟨e, he⟩ else 0
  have hb (e : E) : b e = c n e := by simp [b, e.property]
  refine ⟨E, b, hn, ?_, ?_⟩
  · rw [← sum_coe_sort]
    simpa only [hb] using hmass n hnorm
  intro w x hx y hy l hxy
  rw [meshOn hs w hx, meshOn hs w hy, simplexDiff, hxy, map_smul, real_inner_smul_right,
    ← sum_coe_sort E]
  change l * inner ℝ n (D w n) = _
  rw [hc]
  simp only [hb]

end Fcc
