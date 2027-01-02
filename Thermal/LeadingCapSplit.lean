/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapSingular

@[expose] public section

/-!
# Cutting one coordinate from a circular density

All identities use ordinary chord distances. In particular they hold at
collisions without passing through the logarithm of the determinant.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

open Morris

variable {m : ℕ} {γ : ℝ} {a : ℂ}

theorem others_zero (x : Fin (m + 1) → Circle) (j : Fin m) :
    others 0 x j = x j.succ := by simp [others]

private theorem row_chord {n : ℕ} (x : Fin n → Circle) (i : Fin n) :
    (∏ j ∈ Finset.Ioi i, dist (x i) (x j)) =
      ∏ j, if i < j then dist (x i) (x j) else 1 := by
  have h : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
  rw [h, Finset.prod_filter]

theorem chord_cut (x : Fin (m + 1) → Circle) :
    chordProduct x = (∏ j, dist (x 0) (others 0 x j)) * chordProduct (others 0 x) := by
  simp_rw [chordProduct, row_chord, others_zero]
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    simp

/-- The constant multiplying a one-coordinate insertion. -/
def insertion (m : ℕ) (γ : ℝ) : ℝ := normalizer m γ / (normalizer (m + 1) γ * (2 * π))

theorem insertion_pos (m : ℕ) (hγ : 0 < γ) : 0 < insertion m γ :=
  div_pos (normalizer_pos m hγ) (mul_pos (normalizer_pos _ hγ) two_pi_pos)

theorem sharp_cut (hγ : 0 < γ) (x : Fin (m + 1) → Circle) :
    Sharp.P (m + 1) γ x =
      insertion m γ * Sharp.P m γ (others 0 x) *
        ∏ j, dist (x 0) (others 0 x j) ^ (2 * γ) := by
  have hm := normalizer_pos m hγ
  rw [sharp_formula hγ, sharp_formula hγ, insertion, chord_cut, pow_succ (2 * π),
    Real.mul_rpow (Finset.prod_nonneg fun _ _ => dist_nonneg) (chordProduct_nonneg _),
    Real.finsetProd_rpow _ _ (fun _ _ => dist_nonneg)]
  field_simp

theorem jac_cut (a : ℂ) (x : Fin (m + 1) → Circle) :
    jac a x = K a (x 0) * jac a (others 0 x) := by
  simp_rw [jac, others_zero]
  rw [Fin.prod_univ_succ]

theorem others_shifts (ha : ‖a‖ < 1) (x : Fin (m + 1) → Circle) :
    others 0 (shifts ha x) = shifts ha (others 0 x) := rfl

theorem pull_ensemble (ha : ‖a‖ < 1) (γ : ℝ) (x : Fin m → Circle) :
    jac a x * ensembleAt m γ (opposite ha) (shifts ha x) = Sharp.P m γ x := by
  rw [ensembleAt, ← mul_assoc, inverse_jac, one_mul, shifts_left ha x]

theorem pull_poisson (ha : ‖a‖ < 1) (y : Circle) :
    K a y * poissonP (-a) (move a y) = (2 * π)⁻¹ := by
  rw [poissonP, mul_left_comm, kernel_cancel ha, mul_one]

end Thermal.Stability.Rate.Leading.Cap
