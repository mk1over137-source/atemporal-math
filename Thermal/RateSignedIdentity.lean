/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedBound

@[expose] public section

/-!
# The cut imbalance and the real mode as integrals
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} {v : Circle → ℝ}

theorem cutSign_integral (hi : Integrable v ν) (t : ℝ) :
    Integrable (fun z => v z * cutSign t z) ν ∧
      (∫ z, v z * cutSign t z ∂ν) = 2 * localMass ν v t 1 - ∫ z, v z ∂ν := by
  have e (z : Circle) : v z * cutSign t z =
      2 * (if dist 1 z < t then v z else 0) - v z := by
    unfold cutSign
    split <;> ring
  have h := (local_integrable hi t 1).const_mul (2 : ℝ)
  simp_rw [e]
  refine ⟨h.sub hi, ?_⟩
  rw [integral_sub h hi, integral_const_mul, localMass]

theorem real_mode_integral (hi : Integrable v ν) (k : ℕ) :
    Integrable (fun z => v z * ((z : ℂ) ^ (k + 1)).re) ν ∧
      (∫ z, v z * ((z : ℂ) ^ (k + 1)).re ∂ν) =
        ((k : ℝ) + 1) * (circleModes ν v k).re := by
  have h := power_integrable hi (k + 1)
  have hm : Integrable (fun z => ((v z : ℂ) * (z : ℂ) ^ (k + 1)).re) ν := h.re
  have he : (∫ z, ((v z : ℂ) * (z : ℂ) ^ (k + 1)).re ∂ν) =
      (∫ z, (v z : ℂ) * (z : ℂ) ^ (k + 1) ∂ν).re := integral_re h
  rw [← circle_moment, Complex.smul_re, Complex.conj_re, smul_eq_mul] at he
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
    And.intro hm he
end Thermal.Stability.Rate
