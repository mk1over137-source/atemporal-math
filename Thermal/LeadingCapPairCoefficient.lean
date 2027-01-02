/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapPairEdge

@[expose] public section

/-!
# Normalization of the two-label term
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


open Morris

variable {l m : ℕ} {a : ℂ} {γ : ℝ}

/-- Scalar remaining after the two labels form a two-particle circular ensemble. -/
def added (l : ℕ) (γ : ℝ) : ℝ :=
  ((l + 1 : ℕ) : ℝ) ^ (γ - 1) * normalizer 2 γ * normalizer l γ /
    ((((l + 1 : ℕ) : ℝ) + 1) * normalizer (l + 1) γ)

private theorem pair_cost (ha : ‖a‖ < 1) (hm : 0 < m) (γ : ℝ) (u : Fin 2 → Circle) :
    jac (-a) u * first m a γ (move (-a) (u 0)) * K (-a) (move (-a) (u 1)) *
        edge m a γ (move (-a) (u 0)) (move (-a) (u 1)) =
      (2 * π)⁻¹ * (m : ℝ) ^ (γ - 1) * price a γ *
        dist (u 0) (u 1) ^ (2 * γ) * ∏ i, factor (-a) m γ (u i) := by
  have h : K (-a) (u 0) * first m a γ (move (-a) (u 0)) * stretch (-a) (u 0) ^ (2 * γ) =
      (2 * π)⁻¹ * factor (-a) m γ (u 0) := by
    rw [pull_first_light ha, factor]
    ring
  have hr := pull_rest_light ha hm γ (u 1)
  rw [edge, cross_same_neg ha, Real.mul_rpow dist_nonneg (stretch_pos (opposite ha) _).le,
    jac, Fin.prod_univ_two, Fin.prod_univ_two]
  calc
    _ = (K (-a) (u 0) * first m a γ (move (-a) (u 0)) * stretch (-a) (u 0) ^ (2 * γ)) *
          (K (-a) (u 1) * K (-a) (move (-a) (u 1)) * rest m a γ (move (-a) (u 1))) *
          dist (u 0) (u 1) ^ (2 * γ) := by ring
    _ = _ := by rw [h, hr]; ring

theorem pair_coefficient (ha : ‖a‖ < 1) (l : ℕ) (hγ : 0 < γ) (u : Fin 2 → Circle) :
    (((l + 1 : ℕ) : ℝ) + 1)⁻¹ * insertion l γ *
      (jac (-a) u * first (l + 1) a γ (move (-a) (u 0)) * K (-a) (move (-a) (u 1)) *
        edge (l + 1) a γ (move (-a) (u 0)) (move (-a) (u 1))) =
      price a γ * added l γ * (Sharp.P 2 γ u * ∏ i, factor (-a) (l + 1 : ℕ) γ (u i)) := by
  have hp := normalizer_pos 2 hγ
  rw [pair_cost ha (Nat.succ_pos l), sharp_two hγ, added, insertion]
  field_simp

end Thermal.Stability.Rate.Leading.Cap
