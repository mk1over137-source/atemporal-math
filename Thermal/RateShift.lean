/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMoment

@[expose] public section

/-!
# Common disk shifts of two kernels

Parameters follow the Jacobian convention in Thermal.Mobius. In particular
the parameter a represents a Poisson law with first moment conjugate to a.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

/-- New kernel parameter under a common point shift. -/
def pole (u a : ℂ) : ℂ := (a - u) / (1 - a * conj u)

variable {u a b : ℂ}

private theorem denom (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) : 1 - a * conj u ≠ 0 :=
  denominator ha (by rw [Complex.norm_conj]; exact hu.le)

private theorem width_identity (u a : ℂ) :
    ‖1 - a * conj u‖ ^ 2 - ‖a - u‖ ^ 2 = (1 - ‖u‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
    ← Complex.mul_conj', map_sub, map_one, map_mul, starRingEnd_self_apply]
  ring

theorem pole_width (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) :
    1 - ‖pole u a‖ ^ 2 =
      (1 - ‖u‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - a * conj u‖ ^ 2 := by
  have h := norm_ne_zero_iff.mpr (denom hu ha)
  rw [pole, norm_div, div_pow, ← width_identity u a, sub_div, div_self (pow_ne_zero _ h)]

theorem pole_inside (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) : ‖pole u a‖ < 1 := by
  have hp := div_pos (mul_pos (numerator hu) (numerator ha))
    (sq_pos_of_pos (norm_pos_iff.mpr (denom hu ha)))
  rw [← pole_width hu ha] at hp
  nlinarith only [hp, sq_nonneg (‖pole u a‖ - 1)]

private theorem shift_denom (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) (z : Circle) :
    1 - pole u a * (shift hu z : ℂ) = ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * (1 - a * z) /
      ((1 - a * conj u) * (1 - u * z)) := by
  change 1 - pole u a * Mobius.phi u z = _
  have h := denominator hu (Circle.norm_coe z).le
  have k := denom hu ha
  rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, ← Complex.mul_conj']
  unfold pole Mobius.phi
  field_simp
  ring

/-- A common shift moves a complete Poisson profile exactly. -/
theorem kernel_shift (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) (z : Circle) :
    K u z * K (pole u a) (shift hu z) = K a z := by
  have h := (numerator hu).ne'
  have h₁ := norm_ne_zero_iff.mpr (denom hu ha)
  have h₂ := norm_ne_zero_iff.mpr (denominator hu (Circle.norm_coe z).le)
  unfold K
  rw [pole_width hu ha, shift_denom hu ha, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (numerator hu).le]
  field_simp

/-- Complement of the squared pseudohyperbolic distance. -/
def separation (a b : ℂ) : ℝ :=
  (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / ‖1 - a * conj b‖ ^ 2

private theorem pole_factor (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    1 - pole u a * conj (pole u b) =
      ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * (1 - a * conj b) /
        ((1 - a * conj u) * (1 - conj b * u)) := by
  have h₁ := denom hu ha
  have h₂ := denom hb hu
  have h₃ : 1 - conj b * u ≠ 0 := by rwa [mul_comm]
  unfold pole
  rw [map_div₀, map_sub, map_sub, map_one, map_mul, starRingEnd_self_apply,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.mul_conj']
  field_simp
  ring

theorem separation_shift (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    separation (pole u a) (pole u b) = separation a b := by
  have h := (numerator hu).ne'
  have h₁ := norm_ne_zero_iff.mpr (denom hu ha)
  have h₂ := norm_ne_zero_iff.mpr (denom hu hb)
  have h₃ : ‖1 - conj u * b‖ ≠ 0 := by rwa [mul_comm]
  have h₄ := norm_ne_zero_iff.mpr (denom hb ha)
  have he : ‖1 - conj b * u‖ = ‖1 - b * conj u‖ := by
    rw [← Complex.norm_conj (1 - b * conj u), map_sub, map_one, map_mul, starRingEnd_self_apply]
  unfold separation
  rw [pole_width hu ha, pole_width hu hb, pole_factor hu ha hb, norm_div,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (numerator hu).le, he]
  field_simp

/-- For antipodal points the product can only decrease from the balanced frame. -/
theorem antipodal_widths (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) :
    (1 - ‖pole u a‖ ^ 2) * (1 - ‖pole u (-a)‖ ^ 2) ≤ (1 - ‖a‖ ^ 2) ^ 2 := by
  have hn : ‖-a‖ < 1 := by rwa [norm_neg]
  have h : 1 - ‖u‖ ^ 2 ≤ ‖1 - a * conj u‖ * ‖1 - (-a) * conj u‖ := by
    have he : (1 - a * conj u) * (1 - -a * conj u) = 1 - a ^ 2 * conj u ^ 2 := by ring
    rw [← norm_mul, he]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_mul, norm_pow, norm_pow, Complex.norm_conj]
    exact sub_le_sub_left (mul_le_of_le_one_left (sq_nonneg _)
      (by nlinarith only [ha, norm_nonneg a])) _
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (denom hu ha))
  have hq := sq_pos_of_pos (norm_pos_iff.mpr (denom hu hn))
  rw [pole_width hu ha, pole_width hu hn, div_mul_div_comm, div_le_iff₀ (mul_pos hp hq)]
  rw [norm_neg]
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (numerator hu).le h 2)
    (sq_nonneg (1 - ‖a‖ ^ 2))
  linarith only [he]

end Thermal.Stability.Rate
