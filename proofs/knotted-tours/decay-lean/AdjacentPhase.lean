/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import TrigapFactor

/-! # A phase estimate uniform in the offset and sign -/

namespace Adjacency

open Trigap Finset Real
open scoped BigOperators

private theorem shifted_mean (t x : ℝ) :
    (𝔼 b : Bool × Bool, factor (x + t * diff b)) = 1/2 + cos (2*π*x) * factor t / 2 := by
  have he : (𝔼 b : Bool × Bool, phase (x + t * diff b)) = phase x * (factor t : ℂ) := by
    rw [← phase_diff,mul_expect]
    apply expect_congr rfl
    intro b _
    simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hr := congrArg Complex.re he
  simp only [Complex.re_expect,phase,Complex.exp_ofReal_mul_I_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hr
  have hf (y : ℝ) : factor y = 1/2 + cos (2*π*y) / 2 := by
    rw [factor,cos_sq,mul_assoc]
  simp only [hf,expect_add_distrib,expect_const univ_nonempty,←expect_div,hr]

private theorem deficit (t : ℝ) : 4 * |t - (round t : ℝ)|^2 ≤ 1 - factor t := by
  let r := t - (round t : ℝ)
  have hh : |r| ≤ 1/2 := abs_sub_round t
  have hp : 0 ≤ 2*|r| := by positivity
  have hs := le_sin_mul hp (by linarith)
  rw [show π / 2 * (2*|r|) = π*|r| by ring] at hs
  have hc : cos (2 * (π * |r|)) = cos (2 * (π*t)) := by
    have ha : cos (2 * (π * |r|)) = cos (2 * (π*r)) := by
      rcases abs_choice r with h|h
      · rw [h]
      rw [h,mul_neg,mul_neg,cos_neg]
    rw [ha,show 2*(π*r) = 2*(π*t) - (round t:ℝ)*(2*π) by unfold r; ring,
      cos_sub_int_mul_two_pi]
  have h := pow_le_pow_left₀ hp hs 2
  rw [sin_sq_eq_half_sub,hc] at h
  rw [factor,cos_sq]
  change 4*|r|^2 ≤ _
  linarith only [h]

theorem shifted (t x : ℝ) : (𝔼 b : Bool × Bool, factor (x + t * diff b)) ≤
    exp (-2 * |t - (round t : ℝ)|^2) := by
  rw [shifted_mean]
  have h := mul_le_of_le_one_left (factor_nonneg t) (cos_le_one (2*π*x))
  apply le_trans _ (add_one_le_exp _)
  linarith only [h,deficit t]

theorem signed {a : ℝ} (ha : a = 1 ∨ a = -1) (t x : ℝ) :
    (𝔼 b : Bool × Bool, factor (x + t * a * diff b)) ≤ exp (-2 * |t - (round t : ℝ)|^2) := by
  have he : factor (t*a) = factor t := by
    rcases ha with rfl|rfl <;> simp [factor,cos_neg]
  rw [shifted_mean,he,←shifted_mean]
  exact shifted t x

end Adjacency
