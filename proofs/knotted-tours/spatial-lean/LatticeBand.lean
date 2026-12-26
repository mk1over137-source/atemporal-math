/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeShape

/-! # Transfer of a small interval lower estimate to a single lattice site -/
open MeasureTheory
namespace LatticeLimit
noncomputable section
variable {μ : ProbabilityMeasure ℤ} {T L δ : ℝ}

private theorem card_upper (a b : ℝ) (h : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b-a+1 := by
  rw [Int.card_Icc]
  by_cases he : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg he]
    push_cast
    linarith [Int.floor_le b, Int.le_ceil a]
  rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
  linarith

theorem Gradient.band (g : Gradient μ T L) (hT : 0 < T) (hL : 0 ≤ L) (hd : 0 ≤ δ)
    (k : ℤ) :
    (μ : Measure ℤ).real {i : ℤ | |(i:ℝ)/T - k/T| ≤ 2*δ} ≤
      (4*δ+1/T) * (T * atom μ k + 2*δ*L) := by
  let r := 2 * δ * T
  have hr : 0 ≤ r := by unfold r; positivity
  let s := Finset.Icc ⌈(k:ℝ)-r⌉ ⌊(k:ℝ)+r⌋
  have hs (i : ℤ) : i ∈ s ↔ |(i:ℝ)-k| ≤ r := by
    simp only [s, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have he : {i : ℤ | |(i:ℝ)/T - k/T| ≤ 2*δ} = (s : Set ℤ) := by
    ext i
    rw [Set.mem_ofPred, Finset.mem_coe, hs, ← sub_div, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  let u := T * atom μ k + 2*δ*L
  have hu : 0 ≤ u := add_nonneg (mul_nonneg hT.le measureReal_nonneg) (by positivity)
  have hsite : ∀ i ∈ s, atom μ i ≤ u/T := by
    intro i hi
    have hx := (g.bound i k).trans (mul_le_mul_of_nonneg_right ((hs i).mp hi) hL)
    have hy := (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg T)).trans hx
    apply (le_div_iff₀ hT).mpr
    apply le_of_mul_le_mul_left _ hT
    unfold u
    unfold r at hy
    nlinarith
  have hc : (s.card:ℝ) ≤ 4*δ*T+1 := by
    apply (card_upper ((k:ℝ)-r) ((k:ℝ)+r) (by linarith)).trans
    unfold r
    linarith
  rw [he,finset_mass]
  apply (Finset.sum_le_card_nsmul _ _ _ hsite).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (div_nonneg hu hT.le)).trans
  change _ ≤ (4*δ+1/T)*u
  apply le_of_eq
  field_simp

theorem Gradient.atom_lower (g : Gradient μ T L) (hT : 0 < T) (hL : 0 ≤ L)
    (hd : 0 < δ) (hmesh : 1/T ≤ δ) (k : ℤ) (b err : ℝ)
    (hb : δ*b - err ≤ (μ : Measure ℤ).real {i : ℤ | |(i:ℝ)/T - k/T| ≤ 2*δ}) :
    b/5 - err/(5*δ) - 2*δ*L ≤ T * atom μ k := by
  have hk : 0 ≤ atom μ k := measureReal_nonneg
  have hx := (hb.trans (g.band hT hL hd.le k)).trans
    (mul_le_mul_of_nonneg_right (show 4*δ+1/T ≤ 5*δ by linarith) (by positivity))
  field_simp
  linarith

end
end LatticeLimit
