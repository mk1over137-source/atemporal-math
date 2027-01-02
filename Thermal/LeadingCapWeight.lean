/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapProfile

@[expose] public section

/-!
# The original density in coordinates adapted to the count
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

variable {m : ℕ} {a : ℂ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]

/-- Balanced density with the poles specified independently of the depth. -/
def reference (ν : Measure Circle) (m : ℕ) (a : ℂ) (γ : ℝ)
    (z : Fin (m + 1) → Circle) : ℝ :=
  exp (threshold (m + 1) γ) * weight ν γ (pool m a (-a)) (pool m a (-a)) z

theorem reference_measurable (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ)
    (ha : ‖a‖ < 1) (hγ : 0 < γ) : Measurable (reference ν m a γ) := by
  have hp := (pool_continuous m ha (opposite ha)).measurable
  exact (weight_measurable _ hγ.le hp hp).const_mul _

theorem reference_integrable (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ)
    (ha : ‖a‖ < 1) (hγ : 0 < γ) (hg : γ ≤ 1) :
    Integrable (reference ν m a γ) (configBase ν (m + 1)) :=
  (weight_pool_integrable m ha hγ.le hg).const_mul _

/-- Pair and profile factor for a single label in the remaining ensemble. -/
def edge (m : ℕ) (a : ℂ) (γ : ℝ) (u v : Circle) : ℝ :=
  crossFactor a (-a) u v ^ (2 * γ) * rest m a γ v

theorem reference_factor (hν : ν.real univ = 2 * π) (ha : ‖a‖ < 1) (hγ : 0 < γ)
    {z : Fin (m + 1) → Circle} (hz : Function.Injective z) :
    reference ν m a γ z =
      ((m : ℝ) + 1)⁻¹ * first m a γ (z 0) *
        ensembleAt m γ (opposite ha) (others 0 z) *
        ∏ j, edge m a γ (z 0) (others 0 z j) := by
  have he := weight_factor hν ha (opposite ha) 0 hγ.le hz
    (s := pool m a (-a)) (fun _ => pool_pos m ha (opposite ha) _)
  rw [reference, he, branchCoeff, exp_neg, Nat.cast_add, Nat.cast_one,
    Rate.joint, crossProduct, groupRatio, first, div_eq_mul_inv]
  simp only [edge, rest, Finset.prod_mul_distrib]
  field_simp

theorem edge_heavy (ha : ‖a‖ < 1) (hm : 0 < m) (γ : ℝ) (u v : Circle) :
    edge m a γ (move a u) (move a v) =
      dist u v ^ (2 * γ) * factor a (m : ℝ)⁻¹ γ v := by
  rw [edge, cross_same ha, Real.mul_rpow dist_nonneg (stretch_pos ha v).le,
    pull_rest_heavy ha hm, factor, mul_assoc]

theorem edge_group (ha : ‖a‖ < 1) (hm : 0 < m) (γ : ℝ) (u : Circle) (v : Fin m → Circle) :
    (∏ j, edge m a γ (shift ha u) (shifts ha v j)) =
      (∏ j, dist u (v j) ^ (2 * γ)) * ∏ j, factor a (m : ℝ)⁻¹ γ (v j) := by
  have he := edge_heavy ha hm γ
  rw [move_eq ha] at he
  simp only [shifts, Function.comp_apply, he, Finset.prod_mul_distrib]

end Thermal.Stability.Rate.Leading.Cap
