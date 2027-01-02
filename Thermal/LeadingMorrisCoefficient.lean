/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingMorrisRoot
public import Thermal.LeadingDefs

@[expose] public section

/-!
# Coefficients from the two exceptional counts

When no point occupies the singleton cap the singular moment has m+1
variables. With two points in the cap it has two variables, and the
remaining m−1 variables supply a positive moment.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal.Stability.Rate.Leading.Morris

/-- The Dyson normalisation in Haar probability units. -/
def normalizer (n : ℕ) (γ : ℝ) : ℝ := Gamma (1 + γ * n) / Gamma (1 + γ) ^ n

variable {γ : ℝ}

theorem normalizer_pos (n : ℕ) (hγ : 0 < γ) : 0 < normalizer n γ :=
  div_pos (Gamma_pos_of_pos (by positivity)) (pow_pos (Gamma_pos_of_pos (by positivity)) n)

private theorem reflect_pair (hγ : 0 < γ) (hg : γ < 1 / 2) :
    (Gamma (1 + γ * 2) * Gamma (1 - 2 * γ)) /
      (Gamma (1 + γ) * Gamma (1 - γ)) = (cos (π * γ))⁻¹ := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hγ)
    (show π * γ < π by nlinarith [pi_pos])
  have hc := cos_pos_of_mem_Ioo (show π * γ ∈ Ioo (-(π / 2)) (π / 2) by
    constructor <;> nlinarith [pi_pos])
  rw [mul_comm γ (2 : ℝ), add_comm 1, add_comm 1, Gamma_add_one (mul_pos two_pos hγ).ne',
    Gamma_add_one hγ.ne', mul_assoc, mul_assoc γ, Gamma_mul_Gamma_one_sub,
    Gamma_mul_Gamma_one_sub, show π * (2 * γ) = 2 * (π * γ) by ring, sin_two_mul]
  field_simp
  rw [mul_comm γ π]
  field_simp

variable (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
include hν

/-- The adjacent normalisation quotient from a positive root moment. -/
theorem normalizer_step (hγ : 0 < γ) (m : ℕ) (p : Circle) :
    normalizer m γ * moment ν m γ γ p = normalizer (m + 1) γ := by
  have h := Gamma_pos_of_pos (show 0 < 1 + γ * m by positivity)
  rw [moment_positive ν hν hγ, normalizer, normalizer, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

/-- The missing-singleton coefficient, with the negative power on all m+1 labels. -/
theorem missing_coefficient (hγ : 0 < γ) (hg : γ < 1 / 2) (m : ℕ) (p : Circle) :
    (m : ℝ) ^ (1 - γ) * normalizer (m + 1) γ / ((m + 1 : ℝ) * normalizer m γ) *
      moment ν (m + 1) γ (-γ) p = missing (m + 1) γ := by
  have h₀ := Gamma_pos_of_pos (show 0 < 1 + γ by positivity)
  have h₁ := Gamma_pos_of_pos (show 0 < 1 + γ * m by positivity)
  rw [moment_negative ν hν hγ hg, missing, normalizer, normalizer, pow_succ]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [show (m : ℝ) + 1 - 2 = m - 1 by ring, mul_comm γ ((m : ℝ) + 1), mul_comm γ ((m : ℝ) - 1)]
  field_simp

/-- The two-point factor reduced by Euler reflection. -/
theorem pair_coefficient (hγ : 0 < γ) (hg : γ < 1 / 2) (p : Circle) :
    normalizer 2 γ * moment ν 2 γ (-γ) p = (cos (π * γ))⁻¹ := by
  have h := Gamma_pos_of_pos (show 0 < 1 + γ by positivity)
  rw [moment_negative ν hν hγ hg, normalizer, ← reflect_pair hγ hg]
  norm_num [Gamma_one]
  field_simp

/-- The extra-singleton coefficient. The heavy side has m−1 labels, possibly zero. -/
theorem extra_coefficient (hγ : 0 < γ) (hg : γ < 1 / 2) {m : ℕ} (hm : 0 < m)
    (p q : Circle) :
    ((m + 1).choose 2 : ℝ) * (m : ℝ) ^ (γ - 1) * normalizer 2 γ * normalizer (m - 1) γ /
        ((m + 1 : ℝ) * normalizer m γ) *
      (moment ν 2 γ (-γ) p * moment ν (m - 1) γ γ q) = extra (m + 1) γ := by
  have hn := normalizer_step ν hν hγ (m - 1) q
  rw [Nat.sub_add_cancel hm] at hn
  have hp := normalizer_pos m hγ
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    Real.rpow_sub hmr, Real.rpow_one, extra, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  calc
    _ = ((m : ℝ) ^ γ / 2) * (normalizer 2 γ * moment ν 2 γ (-γ) p) *
          (normalizer (m - 1) γ * moment ν (m - 1) γ γ q) / normalizer m γ := by field_simp
    _ = _ := by
      rw [hn, pair_coefficient ν hν hγ hg, mul_div_cancel_right₀ _ hp.ne']
      ring

end Thermal.Stability.Rate.Leading.Morris
