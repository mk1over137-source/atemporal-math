/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillApprox

@[expose] public section

/-!
# A global integral inequality for arbitrary integrable tilt

Normalize the tilt to its required mass, apply the variational test
for bounded positive tilts and pass to the limit.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ b B : ℝ}
  {σ s : Circle → ℝ}

private theorem bounded_integral (hν : ν.real univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (a : Profile ν σ) (d : BoundedTilt s b B) :
    (∫ z, weight ν γ σ s z ∂configBase ν n) ≤
      (((∫ z, s z ∂ν) / n) ^ (1 - γ)) ^ n := by
  let S := ∫ z, s z ∂ν
  have hS : 0 < S := by
    have he := integral_mono (integrable_const b) (d.integrable (ν := ν)) d.lo
    rw [integral_const, smul_eq_mul, hν] at he
    exact (mul_pos two_pi_pos d.pos).trans_le he
  have hq : 0 < (n : ℝ) / S := div_pos (Nat.cast_pos.mpr hn) hS
  have hm : (∫ z, ((n : ℝ) / S) * s z ∂ν) = n := by
    rw [integral_const_mul, div_mul_cancel₀ _ hS.ne']
  have hu := unit_integral hν hn hγ hg a (d.scale hq) hm
  have hs (z) := (d.positive z).le
  simp_rw [weight_scale ν σ γ hs hq.le, integral_const_mul] at hu
  rw [← le_inv_mul_iff₀ (pow_pos (rpow_pos_of_pos hq (1 - γ)) n)] at hu
  simpa only [mul_one, ← inv_pow, ← Real.inv_rpow hq.le, inv_div] using hu

theorem integral_bound (hν : ν.real univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (a : Profile ν σ)
    (hm : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) :
    (∫ z, weight ν γ σ s z ∂configBase ν n) ≤
      (((∫ z, s z ∂ν) / n) ^ (1 - γ)) ^ n := by
  have h₁ := approx_weight n hγ.le hg a hm hs hi
  have h₂ := (((approx_mass hm hs hi).div_const (n : ℝ)).rpow
    tendsto_const_nhds (Or.inr (sub_pos.mpr hg))).pow n
  exact le_of_tendsto_of_tendsto' h₁ h₂ fun k =>
    bounded_integral hν hn hγ hg a (approx_bounded hm hs k)

theorem integral_exp (hν : ν.real univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (a : Profile ν σ) (hm : Measurable s)
    (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) {h : ℝ} (hp : 0 ≤ h)
    (he : (∫ z, s z ∂ν) = n + h) :
    (∫ z, weight ν γ σ s z ∂configBase ν n) ≤ exp ((1 - γ) * h) := by
  refine (integral_bound hν hn hγ hg a hm hs hi).trans ?_
  have ht : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq := div_pos (add_pos_of_pos_of_nonneg ht hp) ht
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hq) ht.le
  rw [mul_sub, mul_div_cancel₀ _ ht.ne', mul_one, add_sub_cancel_left] at hu
  rw [he, ← Real.log_le_iff_le_exp (pow_pos (rpow_pos_of_pos hq _) n), log_pow, log_rpow hq]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hg.le)]

end Thermal.Stability.Rate.Leading.Fill
