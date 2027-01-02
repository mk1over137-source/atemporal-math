/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualIntensityMeasure
public import Thermal.EqualIntensityTrace
public import Thermal.EqualIdentify

@[expose] public section

/-!
# The normalized endpoint Gibbs weight has the prescribed marginal
-/

open MeasureTheory
open scoped ComplexConjugate Real

noncomputable section

namespace Thermal.Rational

open Filter Real Set Topology Mobius

variable (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    {n : ℕ} {a : Fin n → ℂ}

private theorem weight_continuous (ha : ∀ i, ‖a i‖ < 1) : Continuous (weight a) := by
  have hh : Continuous (fun x : Fin n → Circle => chordProduct x ^ 2) := by
    simpa only [mul_one, Real.rpow_two] using
      Weighted.continuous_weight (n := n) (γ := 1) zero_le_one
  apply hh.mul
  refine continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ => ?_))
  apply Continuous.inv₀ (f := fun x : Fin n → Circle => ‖1 - a j * (x i : ℂ)‖^2)
  · fun_prop
  · intro x
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (denominator (ha j) (Circle.norm_coe (x i)).le))

include hν

theorem profile_potential (ha : ∀ i, ‖a i‖ < 1) (z : Circle) :
    circlePotential ν (profile a) z = ∑ i, -log ‖1 - a i * (z : ℂ)‖ := by
  have h := profile_continuous ha
  have hi := h.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (fun z => profile a z * log (profile a z)) ν :=
    (continuous_mul_log.comp h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := profile_modes (ρ := profile a) hν ha EventuallyEq.rfl
  apply tendsto_nhds_unique (Poisson.V_tendsto hi (profile_nonneg ha) hs z)
  have ht (i : Fin n) : Tendsto (fun s : ℝ => 1 - a i * (exp (-s) : ℂ) * (z : ℂ)) (𝓝[>] 0)
      (𝓝 (1 - a i * (z : ℂ))) := by
    have hh : Continuous (fun s : ℝ => 1 - a i * (exp (-s) : ℂ) * (z : ℂ)) := by fun_prop
    simpa [ContinuousWithinAt] using hh.continuousWithinAt (x := 0) (s := Ioi 0)
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ fun i _ =>
    ((ht i).norm.log (norm_ne_zero_iff.mpr (denominator (ha i) (Circle.norm_coe z).le))).neg)
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact (many_V ha hm hs' z).symm

theorem gibbs_weight (ha : ∀ i, ‖a i‖ < 1) :
    gibbsWeight 1 (chordProduct (n := n)) (profile a) (circlePotential ν (profile a)) =
      weight a := by
  funext x
  simp only [gibbsWeight, weight, mul_one, rpow_two, sub_self, rpow_zero, profile_potential ν hν ha,
    Finset.mul_sum, exp_sum]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
  rw [mul_neg, exp_neg, two_mul, exp_add, exp_log (norm_pos_iff.mpr
    (denominator (ha j) (Circle.norm_coe (x i)).le)), sq]

/-- Existence at the endpoint, with no distinctness requirement on the disk
parameters. The two conclusions use the actual normalized Gibbs density. -/
theorem gibbs_marginal (ha : ∀ i, ‖a i‖ < 1) :
    let μ := Measure.pi fun _ : Fin n => ν
    let ρ := profile a
    let W := gibbsWeight 1 (chordProduct (n := n)) ρ (circlePotential ν ρ)
    HasSummedMarginal μ ν (fun x => W x / ∫ y, W y ∂μ) ρ ∧
    (∫ x, W x / (∫ y, W y ∂μ) ∂μ) = 1 := by
  dsimp only
  rw [gibbs_weight ν hν ha]
  have hw (x : Fin n → Circle) : 0 ≤ weight a x :=
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ =>
      Finset.prod_nonneg fun j _ => inv_nonneg.mpr (sq_nonneg _))
  have hz : (∫ x, weight a x ∂Measure.pi (fun _ : Fin n => ν)) ≠ 0 := by
    unfold weight
    rw [Rational.integral ν hν a ha]
    exact mul_ne_zero (by positivity) (inv_ne_zero (product_ne_zero a ha))
  constructor
  · apply marginal_of_tests ((weight_continuous ha).div_const _)
      (fun x => div_nonneg (hw x) (integral_nonneg hw)) (profile_continuous ha) (profile_nonneg ha)
    intro h hh
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div, weight_test ν hν ha h hh, mul_div_cancel_left₀ _ hz]
  · rw [integral_div, div_self hz]

end Thermal.Rational
