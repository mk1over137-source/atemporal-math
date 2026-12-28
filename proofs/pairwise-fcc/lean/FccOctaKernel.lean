module

public import FccSkew

/-! P12. The octahedral kernel in a frame of opposite half-diagonals. -/

public section

namespace Fcc

/-- Resolve four edge equations into mean, diagonal and mixed terms. -/
private theorem crossEquations (x y P Q U V : Point)
    (pp : inner ℝ (x - y) (P - U) = 0) (pq : inner ℝ (x + y) (P - V) = 0)
    (qp : inner ℝ (x + y) (Q - U) = 0) (qq : inner ℝ (x - y) (Q - V) = 0) :
    inner ℝ x (P + Q) = inner ℝ x (U + V) ∧
    inner ℝ x (P - Q) + inner ℝ y (U - V) = 0 ∧
    inner ℝ x (U - V) + inner ℝ y (P - Q) = 0 := by
  simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right] at *
  constructor
  · linarith
  constructor <;> linarith

private theorem eqOfBasisInner (b : Module.Basis (Fin 3) ℝ Point) {x y : Point}
    (h : ∀ i, inner ℝ (b i) x = inner ℝ (b i) y) : x = y := by
  have he : ∀ z : Point, inner ℝ z x = inner ℝ z y := by
    intro z
    rw [← b.sum_repr z]
    simp only [sum_inner, real_inner_smul_left, h]
  have hz : inner ℝ (x - y) (x - y) = 0 := by
    rw [inner_sub_right, he, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

private theorem zeroDiagonal (d : Fin 3 → ℝ) (h : ∀ i j, i ≠ j → d i + d j = 0) :
    ∀ i, d i = 0 := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide)
  intro i
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> linarith

private theorem octaVelocities (b : Module.Basis (Fin 3) ℝ Point) (p q : Fin 3 → Point)
    (h : ∀ i j, i ≠ j →
      inner ℝ (b i - b j) (p i - p j) = 0 ∧ inner ℝ (b i + b j) (p i - q j) = 0 ∧
      inner ℝ (b i + b j) (q i - p j) = 0 ∧ inner ℝ (b i - b j) (q i - q j) = 0) :
    ∃ (m : Point) (A : Point →ₗ[ℝ] Point), (∀ z, inner ℝ z (A z) = 0) ∧
      ∀ i, p i = m + A (b i) ∧ q i = m - A (b i) := by
  have hc (i j) (hij : i ≠ j) :=
    crossEquations _ _ _ _ _ _ (h i j hij).1 (h i j hij).2.1
      (h i j hij).2.2.1 (h i j hij).2.2.2
  have hmean (i j) : inner ℝ (b i) (p i + q i) = inner ℝ (b i) (p j + q j) := by
    by_cases hij : i = j
    · rw [hij]
    exact (hc i j hij).1
  have hu (i) : p i + q i = p 0 + q 0 :=
    eqOfBasisInner b fun j => (hmean j i).symm.trans (hmean j 0)
  have hd := zeroDiagonal (fun i => inner ℝ (b i) (p i - q i)) (fun i j h => (hc i j h).2.1)
  let v (i : Fin 3) := (2 : ℝ)⁻¹ • (p i - q i)
  have ha (i j) : inner ℝ (b i) (v j) + inner ℝ (b j) (v i) = 0 := by
    simp only [v, real_inner_smul_right, ← mul_add]
    by_cases hij : i = j
    · rw [hij, hd, add_zero, mul_zero]
    rw [(hc i j hij).2.2, mul_zero]
  refine ⟨(2 : ℝ)⁻¹ • (p 0 + q 0), b.constr ℝ v, skewBasis b v ha, ?_⟩
  intro i
  rw [← hu i, Module.Basis.constr_basis]
  unfold v
  constructor <;> module

/-- Zero edge variations in a frame of opposite pairs imply a single rigid velocity.
The basis need not be orthonormal for this implication. -/
theorem octaInFrame (P : Finset Point) (p q : Fin 3 → Point)
    (hP : ∀ x, x ∈ P ↔ ∃ i, x = p i ∨ x = q i)
    (he : ∀ i j, i ≠ j → dist (p i) (p j) = 1 ∧ dist (p i) (q j) = 1 ∧
      dist (q i) (p j) = 1 ∧ dist (q i) (q j) = 1)
    (o : Point) (b : Module.Basis (Fin 3) ℝ Point)
    (hb : ∀ i, p i = o + b i ∧ q i = o - b i)
    (w : Point → Point) (hw : ∀ i ∈ P, ∀ j ∈ P, dist i j = 1 →
      inner ℝ (j - i) (w j - w i) = 0) :
    ∃ (a : Point) (A : Point →ₗ[ℝ] Point), (∀ z, inner ℝ z (A z) = 0) ∧
      ∀ z ∈ P, w z = a + A z := by
  have hp (i) := (hP (p i)).mpr ⟨i, Or.inl rfl⟩
  have hq (i) := (hP (q i)).mpr ⟨i, Or.inr rfl⟩
  have hc (i j) (hij : i ≠ j) :
      inner ℝ (b i - b j) (w (p i) - w (p j)) = 0 ∧
      inner ℝ (b i + b j) (w (p i) - w (q j)) = 0 ∧
      inner ℝ (b i + b j) (w (q i) - w (p j)) = 0 ∧
      inner ℝ (b i - b j) (w (q i) - w (q j)) = 0 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := he i j hij
    have f := hw _ (hp j) _ (hp i) ((dist_comm _ _).trans h₁)
    have g := hw _ (hq j) _ (hp i) ((dist_comm _ _).trans h₂)
    have k := hw _ (hp j) _ (hq i) ((dist_comm _ _).trans h₃)
    have l := hw _ (hq j) _ (hq i) ((dist_comm _ _).trans h₄)
    rw [show p i - p j = b i - b j by rw [(hb i).1, (hb j).1]; abel] at f
    rw [show p i - q j = b i + b j by rw [(hb i).1, (hb j).2]; abel] at g
    rw [show q i - p j = -(b i + b j) by rw [(hb i).2, (hb j).1]; abel,
      inner_neg_left, neg_eq_zero] at k
    rw [show q i - q j = -(b i - b j) by rw [(hb i).2, (hb j).2]; abel,
      inner_neg_left, neg_eq_zero] at l
    exact ⟨f, g, k, l⟩
  obtain ⟨m, A, hA, h⟩ := octaVelocities b (w ∘ p) (w ∘ q) hc
  refine ⟨m - A o, A, hA, ?_⟩
  intro z hz
  obtain ⟨i, rfl | rfl⟩ := (hP z).mp hz
  · rw [show w (p i) = _ from (h i).1, (hb i).1, map_add]
    abel
  · rw [show w (q i) = _ from (h i).2, (hb i).2, map_sub]
    abel

end Fcc
