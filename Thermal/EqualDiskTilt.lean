/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskChord
public import Thermal.EqualGibbsGap
public import Thermal.EqualFields
public import Thermal.Sharp

@[expose] public section

/-!
# Saturation of the partition bound for a common pole
-/

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

variable {a : ℂ} {n : ℕ} {γ s c : ℝ} {V p : ℝ → Circle → ℝ}

private theorem log_tilt (ha : ‖a‖ < 1)
    (hV : ∀ z : Circle, V s z = -(n : ℝ) * log ‖1 - a * (z : ℂ)‖)
    (hp : ∀ z, p s z = K a z) (hc : c = -(n : ℝ)^2 * log (1 - ‖a‖^2))
    (γ : ℝ) (x : Fin n → Circle) :
    log (tilt γ V p s x) = γ * c + (γ * (n - 1 : ℝ) + 1) * log (jac a x) := by
  have h (i : Fin n) : 2 * γ * V s (x i) + (1 - γ) * log (p s (x i)) =
      (γ * (n - 1 : ℝ) + 1) * log (K a (x i)) - γ * n * log (1 - ‖a‖^2) := by
    rw [hV, hp, log_K ha]
    ring
  rw [tilt, log_exp, log_jac ha, hc]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem tilted_density (ha : ‖a‖ < 1)
    (hV : ∀ z : Circle, V s z = -(n : ℝ) * log ‖1 - a * (z : ℂ)‖)
    (hp : ∀ z, p s z = K a z) (hc : c = -(n : ℝ)^2 * log (1 - ‖a‖^2))
    (γ : ℝ) {x : Fin n → Circle} (hx : Function.Injective x) :
    Sharp.P n γ x * tilt γ V p s x =
      exp (γ * c) * (jac a x * Sharp.P n γ (shifts ha x)) := by
  have hd : Function.Injective (shifts ha x) := (shift_left ha).injective.comp hx
  have hpos {y : Fin n → Circle} (hy : Function.Injective y) : 0 < Sharp.P n γ y :=
    mul_pos (by positivity) (rpow_pos_of_pos (chordProduct_pos hy) _)
  have ht : 0 < tilt γ V p s x := exp_pos _
  have hj := jac_pos ha x
  have hx' := hpos hx
  have hd' := hpos hd
  apply log_injOn_pos (by exact mul_pos hx' ht) (by exact mul_pos (exp_pos _) (mul_pos hj hd'))
  rw [log_mul hx'.ne' ht.ne', log_mul (exp_pos _).ne' (mul_pos hj hd').ne',
    log_mul hj.ne' hd'.ne', log_exp, log_tilt ha hV hp hc, Sharp.log_P γ hx, Sharp.log_P γ hd]
  linear_combination γ * pair_change ha hx

variable (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
include hν

theorem partition_eq (ha : ‖a‖ < 1)
    (hV : ∀ z : Circle, V s z = -(n : ℝ) * log ‖1 - a * (z : ℂ)‖)
    (hp : ∀ z, p s z = K a z) (hc : c = -(n : ℝ)^2 * log (1 - ‖a‖^2))
    (hγ : 0 ≤ γ) :
    partition (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)) γ V p s =
      exp (γ * c) := by
  let := Weighted.haar_nullSingleton ν
  let μ := Measure.pi (fun _ : Fin n => ν)
  have hm := (Sharp.P_continuous n hγ).measurable
  have h := (configuration ν ha (n := n)).integral hm
  change ∫ x, tilt γ V p s x ∂μ.withDensity (fun x => ENNReal.ofReal (Sharp.P n γ x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x, exp (γ * c) * (jac a x * Sharp.P n γ (shifts ha x)) ∂μ := by
        refine integral_congr_ae ((distinct_ae ν).mono fun x hx => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (Sharp.P_nonneg n γ x), smul_eq_mul]
        exact tilted_density ha hV hp hc γ hx
    _ = _ := by rw [integral_const_mul, ← h, Sharp.P_mass ν hν n hγ, mul_one]

/-- The common-pole profile saturates at every positive smoothing time. -/
theorem one_gap (hn : 0 < n) (hγ : 0 ≤ γ) (ha : ‖a‖ < 1)
    {t : ℕ → ℂ} (he : ∀ k, t k = (n : ℂ) * a^(k+1) / ((k : ℂ)+1)) :
    Poisson.ZeroGap ν n γ t := by
  intro s hs
  obtain ⟨hV, hp, hc⟩ := one_fields hn ha he hs
  rw [partition_eq ν hν (inside ha hs) hV hp hc hγ, log_exp, sub_self]

end Thermal.Mobius
