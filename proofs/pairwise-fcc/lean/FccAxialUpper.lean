module

public import FccAxialData

/-!
An axial bond is represented by a chain of octahedra. Each octahedron has
three squares, one for each pair of axes. The square perpendicular to the
bond has the opposite sign to the other two.
-/

public section

open Finset
open scoped Classical
noncomputable section

namespace Fcc

private def axialMid (k : ℕ) : Fin 3 → ℤ := ![2 * (k : ℤ) + 1, 0, 0]

private def axialPole (i : Fin 3) (s : Fin 2) : Fin 3 → ℤ :=
  Pi.single i (if s = 0 then -1 else 1)

private def axialVertex (k : ℕ) (i : Fin 3) (s : Fin 2) : Point :=
  meshPoint (axialMid k + axialPole i s)

private theorem axialVertex_lattice (k : ℕ) (i : Fin 3) (s : Fin 2) :
    axialVertex k i s ∈ lattice := by
  rw [axialVertex, mesh_lattice_iff]
  simp only [Pi.add_apply, sum_add_distrib]
  have h : ∑ j, axialPole i s j = if s = 0 then (-1 : ℤ) else 1 := by
    simp [axialPole, Pi.single_apply]
  rw [h]
  simp [axialMid, Fin.sum_univ_three]
  split
  · exact ⟨k, by ring⟩
  · exact ⟨(k : ℤ) + 1, by ring⟩

private theorem axialVertex_apices (k : ℕ) :
    axialVertex k 0 0 = axialSite k ∧ axialVertex k 0 1 = axialSite (k + 1) := by
  constructor <;> apply congrArg meshPoint <;> funext i <;> fin_cases i <;>
    norm_num [axialPole, axialMid, Pi.single_apply]
  ring

private theorem axialMid_on {k n : ℕ} (hk : k < n) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, meshPoint (axialMid k) = t • axialSite n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hk
  have h : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  refine ⟨(2 * k + 1) / (2 * n), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [axialMid, axialSite, meshPoint, grid]
    field_simp

private theorem axialVertex_near {k n : ℕ} (hk : k < n) (i : Fin 3) (s : Fin 2) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, dist (axialVertex k i s) (t • axialSite n) ≤
      (Real.sqrt 2)⁻¹ := by
  obtain ⟨t, ht, he⟩ := axialMid_on hk
  refine ⟨t, ht, ?_⟩
  rw [← he, axialVertex, meshPoint_add, dist_eq_norm, add_sub_cancel_left, meshPoint,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)]
  have hm : ‖grid (axialPole i s)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases s <;> simp [grid, axialPole, Pi.single_apply, Real.norm_eq_abs]
  rw [hm, mul_one]

private def axialFirst : Fin 3 → Fin 3 := ![0, 0, 1]

private def axialSecond : Fin 3 → Fin 3 := ![1, 2, 2]

private abbrev AxialIndex := ℕ × Fin 3 × Fin 2 × Fin 2

private def axialEdge (p : AxialIndex) : Edge :=
  s(axialVertex p.1 (axialFirst p.2.1) p.2.2.1, axialVertex p.1 (axialSecond p.2.1) p.2.2.2)

private theorem axialEdge_unit (p : AxialIndex) : unitBond (axialEdge p) := by
  have ht : ∀ (r : Fin 3) (s t : Fin 2),
      let z := axialPole (axialSecond r) t - axialPole (axialFirst r) s
      z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 2 := by decide
  obtain ⟨k, r, s, t⟩ := p
  refine ⟨_, axialVertex_lattice k (axialFirst r) s, _, axialVertex_lattice k (axialSecond r) t,
    ?_, rfl⟩
  rw [axialVertex, axialVertex, ← meshPoint_sub, add_sub_add_left_eq_sub]
  have h := twice_norm_sq_grid (axialPole (axialSecond r) t - axialPole (axialFirst r) s)
  rw [ht r s t, ← meshPoint] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  push_cast at h
  linarith

private theorem axialEdge_near {n : ℕ} {p : AxialIndex} (hk : p.1 < n) :
    ∀ x ∈ axialEdge p,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (t • axialSite n) ≤ (Real.sqrt 2)⁻¹ := by
  intro x hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact axialVertex_near hk _ _

/-- Summing the two first coordinates separates consecutive octahedra,
even though one vertex is shared. -/
private theorem axialEdge_block {p q : AxialIndex} (he : axialEdge p = axialEdge q) :
    p.1 = q.1 := by
  have hb : ∀ (r : Fin 3) (s t : Fin 2),
      -1 ≤ axialPole (axialFirst r) s 0 + axialPole (axialSecond r) t 0 ∧
      axialPole (axialFirst r) s 0 + axialPole (axialSecond r) t 0 ≤ 1 := by decide
  obtain ⟨k, r, s, t⟩ := p
  obtain ⟨l, u, v, w⟩ := q
  change k = l
  have h₁ := hb r s t
  have h₂ := hb u v w
  simp only [axialEdge, axialVertex, Sym2.eq_iff, meshPoint_injective.eq_iff] at he
  rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  all_goals
    have h₃ := congrFun ha 0
    have h₄ := congrFun hb 0
    simp only [Pi.add_apply, axialMid, Matrix.cons_val_zero] at h₃ h₄
    omega

private theorem axialVertex_eq {k : ℕ} {i j : Fin 3} {s t : Fin 2}
    (h : axialVertex k i s = axialVertex k j t) : i = j ∧ s = t := by
  have h' : ∀ (i j : Fin 3) (s t : Fin 2),
      axialPole i s i = axialPole j t i → i = j ∧ s = t := by decide
  exact h' i j s t (congrFun (add_left_cancel (meshPoint_injective h)) i)

private theorem axialEdge_injective : Function.Injective axialEdge := by
  have ha : ∀ (r u : Fin 3), axialFirst r = axialFirst u → axialSecond r = axialSecond u →
      r = u := by decide
  have hb : ∀ (r u : Fin 3), axialFirst r = axialSecond u → axialSecond r ≠ axialFirst u :=
    by decide
  rintro ⟨k, r, s, t⟩ ⟨l, u, v, w⟩ he
  have h : k = l := axialEdge_block he
  subst l
  simp only [axialEdge, Sym2.eq_iff] at he
  rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain ⟨h₁, rfl⟩ := axialVertex_eq hx
    obtain ⟨h₂, rfl⟩ := axialVertex_eq hy
    rw [ha r u h₁ h₂]
  · exact (hb r u (axialVertex_eq hx).1 (axialVertex_eq hy).1).elim

private theorem axialPole_inner (i : Fin 3) (s : Fin 2) (x : Point) :
    inner ℝ (meshPoint (axialPole i s)) x =
      (Real.sqrt 2)⁻¹ * ((if s = 0 then -1 else 1) * x i) := by
  rw [meshPoint, real_inner_smul_left]
  simp [grid, axialPole, PiLp.inner_apply, Pi.single_apply, RCLike.inner_apply,
    conj_trivial, mul_ite, mul_comm]

private def axialGap (k : ℕ) (w : Point → Point) (i : Fin 3) : ℝ :=
  w (axialVertex k i 1) i - w (axialVertex k i 0) i

/-- The four variations of a square only see the radial velocity gaps. -/
private theorem axialSquare (k : ℕ) (w : Point → Point) (i j : Fin 3) :
    (∑ s : Fin 2, ∑ t : Fin 2,
      edgeForm w s(axialVertex k i s, axialVertex k j t)) =
      2 * (Real.sqrt 2)⁻¹ * (axialGap k w i + axialGap k w j) := by
  have h (s t : Fin 2) : axialVertex k j t - axialVertex k i s =
      meshPoint (axialPole j t) - meshPoint (axialPole i s) := by
    rw [axialVertex, axialVertex, meshPoint_add, meshPoint_add, add_sub_add_left_eq_sub]
  simp only [edgeForm, Sym2.lift_mk, h]
  simp only [inner_sub_left, axialPole_inner, PiLp.sub_apply,
    Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte, axialGap]
  ring

private def axialWeight (r : Fin 3) : ℝ :=
  if r = 2 then -(Real.sqrt 2 / 4) else Real.sqrt 2 / 4

private theorem axialBlock (k : ℕ) (w : Point → Point) :
    (∑ p : Fin 3 × Fin 2 × Fin 2, axialWeight p.1 * edgeForm w (axialEdge (k, p))) =
      w (axialSite (k + 1)) 0 - w (axialSite k) 0 := by
  simp only [Fintype.sum_prod_type, ← mul_sum, axialEdge, axialSquare]
  have hv : axialGap k w 0 = w (axialSite (k + 1)) 0 - w (axialSite k) 0 := by
    rw [axialGap, (axialVertex_apices k).1, (axialVertex_apices k).2]
  norm_num [Fin.sum_univ_three, axialFirst, axialSecond, axialWeight, hv]
  field_simp
  ring

private theorem axialZero : axialSite 0 = 0 := by
  rw [← norm_eq_zero, axial_norm]
  simp

private theorem axialLong (n : ℕ) (w : Point → Point) :
    longForm (axialSite n) w = w (axialSite n) 0 - w (axialSite 0) 0 := by
  rw [axialZero]
  by_cases hn : n = 0
  · simp [hn, axialZero, longForm]
  have hy : axialSite n 1 = 0 := by simp [axialSite, meshPoint, grid]
  have hz : axialSite n 2 = 0 := by simp [axialSite, meshPoint, grid]
  simp only [longForm, axial_norm, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hy, hz, axial_coord, mul_zero, add_zero]
  field_simp

private def axialChain (n : ℕ) : Finset Edge :=
  ((range n) ×ˢ (univ : Finset (Fin 3 × Fin 2 × Fin 2))).image axialEdge

private def axialCoeff (n : ℕ) : Edge → ℝ :=
  Function.extend axialEdge (fun p => if p.1 < n then axialWeight p.2.1 else 0) 0

private theorem axialCoeff_eq {n : ℕ} {p : AxialIndex} (h : p.1 < n) :
    axialCoeff n (axialEdge p) = axialWeight p.2.1 := by
  rw [axialCoeff, axialEdge_injective.extend_apply, ite_eq_left h]

private theorem axialChain_spec (n : ℕ) (e : Edge) (he : e ∈ axialChain n) :
    unitBond e ∧ |axialCoeff n e| = Real.sqrt 2 / 4 ∧
      ∀ x ∈ e, ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (t • axialSite n) ≤ (Real.sqrt 2)⁻¹ := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  have hk := mem_range.mp (mem_product.mp hp).1
  refine ⟨axialEdge_unit p, ?_, axialEdge_near hk⟩
  rw [axialCoeff_eq hk, axialWeight]
  split <;> simp [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 / 4)]

private theorem axialChain_rep (n : ℕ) :
    represents (axialSite n) (axialChain n) (axialCoeff n) := by
  intro w
  rw [axialLong, ← sum_range_sub (fun k => w (axialSite k) 0) n,
    axialChain, sum_image axialEdge_injective.injOn, sum_product]
  refine sum_congr rfl fun k hk => ?_
  rw [← axialBlock k w]
  refine sum_congr rfl fun p _ => ?_
  rw [axialCoeff_eq (p := (k, p)) (mem_range.mp hk)]

private theorem axialChain_mass (n : ℕ) :
    (∑ e ∈ axialChain n, |axialCoeff n e|) = 3 * ‖axialSite n‖ := by
  have h : ∀ e ∈ axialChain n, |axialCoeff n e| = Real.sqrt 2 / 4 :=
    fun e he => (axialChain_spec n e he).2.1
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, axial_norm, axialChain,
    card_image_of_injective _ axialEdge_injective]
  simp only [card_product, card_range, card_univ, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- Consecutive octahedra attain the mass and peak bounds within the stated tube. -/
theorem axialUpperProof : axialUpper := by
  intro n _
  refine ⟨axialChain n, axialCoeff n, ?_, axialChain_rep n, axialChain_mass n⟩
  intro e he
  obtain ⟨hu, hw, hs⟩ := axialChain_spec n e he
  exact ⟨hu, hw.le, hs⟩

end Fcc
