module

public import FccAxial
import FccAxialData

/-! Test the representation on an affine field and on a perturbation at the origin.
Only the four forward edges there require a larger bound. -/

public section

open Finset
open scoped Classical RealInnerProductSpace

noncomputable section

namespace Fcc

/-- The transverse integer coordinates when the first coordinate equals one. -/
private def axialTransverse : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1)}

private def axialForward : Finset Edge :=
  axialTransverse.image fun q => s(0, meshPoint ![1, q.1, q.2])

private theorem axialTransverse_mem (a b : ℤ) (h : a ^ 2 + b ^ 2 = 1) :
    (a, b) ∈ axialTransverse := by
  obtain ⟨_, _⟩ := abs_lt.mp (abs_lt_of_sq_lt_sq
    (show a ^ 2 < 2 ^ 2 by linarith [sq_nonneg b]) (by decide))
  obtain ⟨_, _⟩ := abs_lt.mp (abs_lt_of_sq_lt_sq
    (show b ^ 2 < 2 ^ 2 by linarith [sq_nonneg a]) (by decide))
  interval_cases a <;> interval_cases b <;> norm_num at h <;> decide

/-- The signed projection also identifies the exceptional edges for a point load. -/
private theorem axialProjection {x : Point} (hx : x ∈ gridNodes) (hu : ‖x‖ = 1) :
    Real.sqrt 2 * x 0 = -1 ∨ Real.sqrt 2 * x 0 = 0 ∨
      Real.sqrt 2 * x 0 = 1 ∧ s(0, x) ∈ axialForward := by
  obtain ⟨z, rfl⟩ := hx
  have hz := twice_norm_sq_grid z
  rw [← meshPoint, hu, one_pow, mul_one] at hz
  have he : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 2 := by exact_mod_cast hz.symm
  have hc : Real.sqrt 2 * meshPoint z 0 = z 0 := by
    change Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (z 0 : ℝ)) = _
    rw [mul_inv_cancel_left₀ (by positivity : Real.sqrt 2 ≠ 0)]
  rw [hc]
  have hb := abs_lt.mp (abs_lt_of_sq_lt_sq
    (show z 0 ^ 2 < 2 ^ 2 by linarith [sq_nonneg (z 1), sq_nonneg (z 2)]) (by decide))
  rcases (show z 0 = -1 ∨ z 0 = 0 ∨ z 0 = 1 by omega) with h | h | h
  · exact Or.inl (by rw [h]; norm_num)
  · exact Or.inr (Or.inl (by rw [h]; norm_num))
  refine Or.inr (Or.inr ⟨by rw [h]; norm_num, ?_⟩)
  rw [h] at he
  refine mem_image.mpr ⟨(z 1, z 2), axialTransverse_mem _ _ (by linarith), ?_⟩
  have hv : ![1, z 1, z 2] = z := by
    funext i
    fin_cases i
    · exact h.symm
    · rfl
    · rfl
  change s(0, meshPoint ![1, z 1, z 2]) = s(0, meshPoint z)
  rw [hv]

/-- The perturbation parameter measures the shift of the origin in multiples of √2. -/
private def axialField (t : ℝ) (x : Point) : Point :=
  (4 * x 0 - if x = 0 then t * Real.sqrt 2 else 0) • EuclideanSpace.single 0 (1 : ℝ) - x

private theorem axialPairing (t : ℝ) (x : Point) :
    ⟪x, axialField t x - axialField t 0⟫ =
      4 * (x 0) ^ 2 + t * (Real.sqrt 2 * x 0) - ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [axialField, ite_eq_right hx, ↓reduceIte, PiLp.zero_apply, inner_sub_right,
    real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial,
    real_inner_self_eq_norm_sq, inner_zero_right]
  ring

private theorem axialTestValue {n : ℕ} (hn : 0 < n) (t : ℝ) :
    longForm (axialSite n) (axialField t) = 3 * ‖axialSite n‖ + t * Real.sqrt 2 := by
  rw [longForm, axialPairing, axial_coord, axial_norm, div_eq_iff (by positivity)]
  ring

/-- Forward, backward and equatorial edges at the origin have respective variations
1 + t, 1 − t and −1. -/
private theorem axialOriginBound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2)
    {x : Point} (hx : x ∈ gridNodes) (hu : ‖x‖ = 1) :
    |edgeForm (axialField t) s(0, x)| ≤ 1 + if s(0, x) ∈ axialForward then t else 0 := by
  have he : edgeForm (axialField t) s(0, x) =
      2 * (Real.sqrt 2 * x 0) ^ 2 + t * (Real.sqrt 2 * x 0) - 1 := by
    simp only [edgeForm, Sym2.lift_mk, sub_zero, axialPairing, hu, mul_pow,
      Real.sq_sqrt two_pos.le]
    ring
  have hp : 0 ≤ if s(0, x) ∈ axialForward then t else 0 :=
    ite_nonneg ht le_rfl
  rw [he, abs_le]
  rcases axialProjection hx hu with h | h | ⟨h, hm⟩
  · rw [h]
    constructor <;> linarith
  · rw [h]
    constructor <;> linarith
  · rw [h, ite_eq_left hm]
    constructor <;> linarith

/-- Away from the origin the difference field is independent of t. -/
private theorem axialFreeBound (t : ℝ) {x y : Point} (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : y - x ∈ gridNodes) (hu : ‖y - x‖ = 1) :
    |edgeForm (axialField t) s(x, y)| ≤ 1 := by
  have he : axialField t y - axialField t x =
      axialField 0 (y - x) - axialField 0 0 := by
    simp only [axialField, ite_eq_right hx, ite_eq_right hy, zero_mul, ite_self,
      PiLp.zero_apply, PiLp.sub_apply, sub_zero, mul_zero, zero_smul, mul_sub, sub_smul]
    rw [sub_sub_sub_comm]
  have hb := axialOriginBound (t := 0) le_rfl (by norm_num) hl hu
  simpa only [edgeForm, Sym2.lift_mk, he, sub_zero, ite_self, add_zero] using hb

private theorem axialEdgeBound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) {e : Edge}
    (he : unitBond e) :
    |edgeForm (axialField t) e| ≤ 1 + if e ∈ axialForward then t else 0 := by
  obtain ⟨x, hx, y, hy, hu, rfl⟩ := he
  by_cases h : x = 0
  · subst x
    rw [sub_zero] at hu
    exact axialOriginBound ht ht' (lattice_nodes hy) hu
  by_cases h' : y = 0
  · subst y
    rw [norm_sub_rev, sub_zero] at hu
    rw [Sym2.eq_swap]
    exact axialOriginBound ht ht' (lattice_nodes hx) hu
  apply (axialFreeBound t h h' (lattice_nodes (sub_mem_lattice hy hx)) hu).trans
  exact le_add_of_nonneg_right (ite_nonneg ht le_rfl)

/-- Sum over the given finite edge set. Since edges are unordered, the exceptional
part contributes at most four copies of the peak coefficient times t. -/
private theorem axialMass {E : Finset Edge} {c : Edge → ℝ} {B t : ℝ}
    (hB : 0 ≤ B) (hc : ∀ e ∈ E, unitBond e ∧ |c e| ≤ B) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    (∑ e ∈ E, c e * edgeForm (axialField t) e) ≤ (∑ e ∈ E, |c e|) + 4 * (B * t) := by
  have ha : (E.filter (· ∈ axialForward)).card ≤ 4 := by
    have hs : E.filter (· ∈ axialForward) ⊆ axialForward := fun _ he => (mem_filter.mp he).2
    exact (card_le_card hs).trans (card_image_le.trans
      (by decide : axialTransverse.card ≤ 4))
  calc
    _ ≤ ∑ e ∈ E, (|c e| + if e ∈ axialForward then B * t else 0) := by
      apply sum_le_sum
      intro e he
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (axialEdgeBound ht ht' (hc e he).1)
        (abs_nonneg (c e))).trans ?_
      rw [mul_add, mul_one]
      apply add_le_add_right
      split
      · exact mul_le_mul_of_nonneg_right (hc e he).2 ht
      · rw [mul_zero]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast ha) (mul_nonneg hB ht)) _

/-- The affine test gives the mass bound. Moving its value at zero by twice the
axial spacing gives the joint bound on mass and peak. -/
theorem axialLowerProof : axialLower := by
  intro n hn E c B hB hc hr
  have h (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 2) :
      3 * ‖axialSite n‖ + t * Real.sqrt 2 ≤ (∑ e ∈ E, |c e|) + 4 * (B * t) := by
    rw [← axialTestValue hn, hr]
    exact axialMass hB hc ht ht'
  constructor
  · simpa using h 0 le_rfl zero_le_two
  · linarith only [h 2 zero_le_two le_rfl]

end Fcc
