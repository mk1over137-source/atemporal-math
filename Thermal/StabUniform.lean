/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabConvolution
public import Thermal.PotentialLog

@[expose] public section

/-!
# Uniform control of the tilted ensemble away from smoothing time zero
-/

open MeasureTheory Filter Real
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Stability

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Poisson Set

private theorem radius_half (hs : 1 ≤ s) : exp (-s) ≤ 1/2 := by
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp s])

private theorem annulus (hs : 1 ≤ s) (x y : Circle) :
    ‖(y : ℂ) - exp (-s) * (x : ℂ)‖ ∈ Icc (1/2 : ℝ) 2 := by
  have h₁ := norm_sub_le (y : ℂ) ((exp (-s) : ℂ) * (x : ℂ))
  have h₂ := norm_sub_norm_le (y : ℂ) ((exp (-s) : ℂ) * (x : ℂ))
  simp only [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
    mul_one] at h₁ h₂
  constructor <;> linarith [radius_half hs]

private theorem kernel_bounds (hs : 1 ≤ s) (x y : Circle) :
    kernel s x y ∈ Icc (1/8 : ℝ) 4 := by
  obtain ⟨hl, hu⟩ := annulus hs x y
  unfold kernel
  have hp := sq_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hl)
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith [radius_half hs, exp_pos (-s)]
  · rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg (exp (-s))]

variable {ν : Measure Circle} {ρ : Circle → ℝ}

theorem p_bounds (h0 : ∀ x, 0 ≤ ρ x) (hn : 0 < n) (hm : ∫ y, ρ y ∂ν = n)
    (hs : 1 ≤ s) (x : Circle) :
    p n (circleModes ν ρ) s x ∈ Icc (1/8 : ℝ) 4 := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have hc := kernel_integrable ν hi (one_pos.trans_le hs) x
  rw [p_integral ν hi hn hm (one_pos.trans_le hs) x]
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm, ← hm, ← integral_mul_const]
    exact integral_mono (hi.mul_const _) hc fun y =>
      mul_le_mul_of_nonneg_left (kernel_bounds hs x y).1 (h0 y)
  · rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm, ← hm, ← integral_mul_const]
    exact integral_mono hc (hi.mul_const _) fun y =>
      mul_le_mul_of_nonneg_left (kernel_bounds hs x y).2 (h0 y)

private theorem log_control {x c : ℝ} (hx : 0 < x) (hu : x ≤ c) (hl : 1 ≤ c * x) :
    |log x| ≤ c := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at h
  rw [abs_le]
  constructor
  · have h' : x⁻¹ ≤ c := by rw [← one_div, div_le_iff₀ hx]; exact hl
    linarith
  · linarith [log_le_sub_one_of_pos hx]

private theorem V_control (h0 : ∀ x, 0 ≤ ρ x) (hn : 0 < n) (hm : ∫ y, ρ y ∂ν = n)
    (hs : 1 ≤ s) (x : Circle) : |V (circleModes ν ρ) s x| ≤ 2 * n := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  rw [V_integral ν hi (one_pos.trans_le hs), ← Real.norm_eq_abs, mul_comm (2 : ℝ) (n:ℝ), ← hm,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  refine ae_of_all _ fun y => ?_
  obtain ⟨hl, hu⟩ := annulus hs x y
  rw [norm_mul, norm_neg, Real.norm_of_nonneg (h0 y), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (log_control (by linarith) hu (by linarith)) (h0 y)

/-- A bound for the absolute logarithm of the joint tilt, uniform over all
marginals of mass n and all times s ≥ 1. -/
def tiltBound (n : ℕ) (γ : ℝ) : ℝ := n * (2 * γ * (2 * n) + (1 - γ) * 8)

theorem tilt_bounds (hγ : 0 ≤ γ) (hg : γ ≤ 1) (h0 : ∀ x, 0 ≤ ρ x) (hn : 0 < n)
    (hm : ∫ y, ρ y ∂ν = n) (hs : 1 ≤ s) (x : Fin n → Circle) :
    tilt γ (V (circleModes ν ρ)) (p n (circleModes ν ρ)) s x ∈
      Icc (exp (-tiltBound n γ)) (exp (tiltBound n γ)) := by
  rw [tilt, mem_Icc, exp_le_exp, exp_le_exp, ← abs_le]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold tiltBound
  rw [show (n : ℝ) * (2 * γ * (2 * n) + (1 - γ) * 8) =
      ∑ _i : Fin n, (2 * γ * (2 * n) + (1 - γ) * 8) by simp [mul_add]]
  refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans ?_
  obtain ⟨hl,hu⟩ := p_bounds h0 hn hm hs (x i)
  rw [abs_mul, abs_mul (1 - γ), abs_of_nonneg (by positivity : 0 ≤ 2 * γ),
    abs_of_nonneg (sub_nonneg.mpr hg)]
  exact add_le_add (mul_le_mul_of_nonneg_left (V_control h0 hn hm hs (x i)) (by positivity))
    (mul_le_mul_of_nonneg_left (log_control (by linarith) (by linarith) (by linarith))
      (sub_nonneg.mpr hg))

end Thermal.Stability
