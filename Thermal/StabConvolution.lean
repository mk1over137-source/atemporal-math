/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabMoment

@[expose] public section

/-!
# Moments and their damping at a positive smoothing time
-/

open MeasureTheory Filter Real
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Stability

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Poisson Mobius Set

private theorem kernel_power (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hs : 0 < s) (k : ℕ) (y : Circle) :
    (∫ z, kernel s z y • (z : ℂ)^(k+1) ∂ν) =
      (2 * π : ℝ) • (((Real.exp (-s) : ℂ) * (y : ℂ)) ^ (k+1)) := by
  let a := conj ((Real.exp (-s) : ℂ) * (y : ℂ))
  have ha : ‖a‖ < 1 := by
    simpa only [a, Complex.norm_conj, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le] using radius_lt hs
  have he (z : Circle) : kernel s z y = K a z := by
    rw [kernel_symm, kernel, K, ← norm_numerator]
    simp only [a, starRingEnd_self_apply, Complex.norm_conj, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  simp_rw [he, kernel_moment ν hν ha, a, starRingEnd_self_apply]

variable {ρ : Circle → ℝ}

theorem smoothed_moment (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hi : Integrable ρ ν) (hn : 0 < n) (hm : ∫ y, ρ y ∂ν = n)
    (hs : 0 < s) (k : ℕ) :
    (∫ z, (p n (circleModes ν ρ) s z : ℂ) * (z : ℂ) ^ (k+1) ∂ν) =
      (((2 * π : ℝ) : ℂ) * (Real.exp (-s) : ℂ) ^ (k+1) / n) *
        (((k : ℝ) + 1) • conj (circleModes ν ρ k)) := by
  let f (z y : Circle) := ((ρ y * kernel s z y : ℝ) : ℂ) * (z : ℂ)^(k+1)
  have hf : Integrable (Function.uncurry f) (ν.prod ν) := by
    have ht := (prod_integrable ν hi hs).ofReal (𝕜 := ℂ)
    exact ht.mul_bdd (g := fun a : Circle × Circle => (a.1 : ℂ)^(k+1))
      (by fun_prop) (c := 1) (ae_of_all _ fun a => by simp)
  have h (z : Circle) : (p n (circleModes ν ρ) s z : ℂ) * (z : ℂ) ^ (k+1) =
      (∫ y, f z y ∂ν) / n := by
    rw [p_integral ν hi hn hm hs z, Complex.ofReal_div, Complex.ofReal_natCast,
      ← integral_complex_ofReal, div_mul_eq_mul_div, ← integral_mul_const]
  have hy (y : Circle) : (∫ z, f z y ∂ν) =
      ((2 * π : ℝ) : ℂ) * (Real.exp (-s) : ℂ) ^ (k+1) * ((ρ y : ℂ) * (y : ℂ) ^ (k+1)) := by
    have hx := kernel_power ν hν hs k y
    simp_rw [Complex.real_smul] at hx
    simp only [f, Complex.ofReal_mul, mul_assoc, integral_const_mul]
    rw [hx, mul_pow, Complex.ofReal_mul]
    ring
  simp_rw [h]
  rw [integral_div, integral_integral_swap hf, circle_moment]
  simp_rw [hy, integral_const_mul, div_mul_eq_mul_div]

/-- Cauchy--Schwarz against the constant function for finite Haar measure. -/
theorem average_sq (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    {v : Circle → ℂ} (hv : Continuous v) :
    (∫ z, ‖v z‖ ∂ν)^2 ≤ 2 * π * (∫ z, ‖v z‖^2 ∂ν) := by
  let a := ∫ z, ‖v z‖ ∂ν
  let m := 2 * π
  have hi := hv.norm.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun z => ‖v z‖^2) ν := (hv.norm.pow 2).integrable_of_hasCompactSupport (μ := ν)
    (HasCompactSupport.of_compactSpace _)
  have h : 0 ≤ ∫ z, m^2 * ‖v z‖^2 - (2 * m * a) * ‖v z‖ + a^2 ∂ν := by
    apply integral_nonneg
    intro x
    change 0 ≤ m^2 * ‖v x‖^2 - (2 * m * a) * ‖v x‖ + a^2
    nlinarith [sq_nonneg (m * ‖v x‖ - a)]
  rw [integral_add (show Integrable (fun z => m^2 * ‖v z‖^2 - (2*m*a)*‖v z‖) ν from
      (hj.const_mul _).sub (hi.const_mul _)) (integrable_const _),
    integral_sub (hj.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul, hν] at h
  apply le_of_mul_le_mul_left _ Real.two_pi_pos
  dsimp [a, m] at h
  linarith only [h]

end Thermal.Stability
