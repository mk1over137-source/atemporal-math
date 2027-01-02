/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapWeight

@[expose] public section

/-!
# The zero-count contribution

Move all coordinates in the same direction. The heavy ensemble supplies
m labels, the remaining cross interactions insert the last label in it.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

open Morris

variable {m : ℕ} {a : ℂ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]

/-- Coefficient multiplying the m+1 particle root moment. -/
def absent (m : ℕ) (γ : ℝ) : ℝ :=
  (m : ℝ) ^ (1 - γ) * normalizer (m + 1) γ / ((m + 1 : ℝ) * normalizer m γ)

private theorem absent_insert (hγ : 0 < γ) :
    absent m γ * insertion m γ = ((m : ℝ) + 1)⁻¹ * (2 * π)⁻¹ * (m : ℝ) ^ (1 - γ) := by
  have hp := normalizer_pos m hγ
  have hq := normalizer_pos (m + 1) hγ
  unfold absent insertion
  field_simp

private theorem zero_pull_raw (hν : ν.real univ = 2 * π) (ha : ‖a‖ < 1)
    (hm : 0 < m) (hγ : 0 < γ) {x : Fin (m + 1) → Circle} (hx : Function.Injective x) :
    jac a x * reference ν m a γ (shifts ha x) =
      ((m : ℝ) + 1)⁻¹ * ((2 * π)⁻¹ * (m : ℝ) ^ (1 - γ) * price a γ *
        factor a (m : ℝ)⁻¹ γ (x 0)) * Sharp.P m γ (others 0 x) *
      ((∏ j, dist (x 0) (others 0 x j) ^ (2 * γ)) *
        ∏ j, factor a (m : ℝ)⁻¹ γ (others 0 x j)) := by
  have h := pull_first_heavy ha hm γ (x 0)
  rw [move_eq ha] at h
  have hy : Function.Injective (shifts ha x) := (shift_left ha).injective.comp hx
  rw [reference_factor hν ha hγ hy, jac_cut, others_shifts,
    show shifts ha x 0 = shift ha (x 0) from rfl, edge_group ha hm, ← h,
    ← pull_ensemble ha γ (others 0 x)]
  ring

theorem zero_pull (hν : ν.real univ = 2 * π) (ha : ‖a‖ < 1)
    (hm : 0 < m) (hγ : 0 < γ) {x : Fin (m + 1) → Circle} (hx : Function.Injective x) :
    jac a x * reference ν m a γ (shifts ha x) =
      price a γ * absent m γ *
        (Sharp.P (m + 1) γ x * ∏ i, factor a (m : ℝ)⁻¹ γ (x i)) := by
  rw [zero_pull_raw hν ha hm hγ hx, sharp_cut hγ x, Fin.prod_univ_succAbove
    (fun i => factor a (m : ℝ)⁻¹ γ (x i)) 0]
  unfold others
  conv_rhs =>
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (price a γ) (absent m γ),
      ← mul_assoc (absent m γ), absent_insert hγ]
  ring

end Thermal.Stability.Rate.Leading.Cap
