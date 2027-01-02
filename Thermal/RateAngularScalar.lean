/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularMap

@[expose] public section

/-!
# Factoring a unit phase into interior parameters
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped ComplexConjugate

theorem phase_half {q : ℂ} (hq : ‖q‖ = 1) (hn : q ≠ -1) : ‖(q - 1) / 2‖ < 1 := by
  have he : q + 1 ≠ 0 := fun h => hn (eq_neg_of_add_eq_zero_left h)
  have hs := sq_pos_of_pos (norm_pos_iff.mpr he)
  rw [norm_add_sq_real, hq, norm_one] at hs
  have ht := norm_sub_sq_real q (1 : ℂ)
  rw [hq, norm_one] at ht
  have h : ‖q - 1‖ < 2 := by nlinarith only [hs, ht]
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith only [h]

theorem disk_product {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ u v : ℂ, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧ v * conj u = z := by
  obtain ⟨r, hr, ht⟩ := exists_between hz
  have h := (norm_nonneg z).trans_lt hr
  have he : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg h.le]
  refine ⟨r, z / r, he.trans_lt ht, ?_, ?_⟩
  · rw [norm_div, he]
    exact (div_lt_one h).mpr hr
  rw [Complex.conj_ofReal, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')]

theorem phase_parameters {q : ℂ} (hq : ‖q‖ = 1) (hn : q ≠ -1) :
    ∃ u v : ℂ, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧ (1 + v * conj u) / (1 + u * conj v) = q := by
  obtain ⟨u, v, hu, hv, h⟩ := disk_product (phase_half hq hn)
  have hc := congrArg (conj : ℂ → ℂ) h
  rw [map_mul, starRingEnd_self_apply, mul_comm (conj v) u, map_div₀, map_sub,
    map_ofNat, map_one] at hc
  have hq' : q * conj q = 1 := by rw [Complex.mul_conj', hq]; norm_num
  refine ⟨u, v, hu, hv, ?_⟩
  rw [div_eq_iff (pole_plus_den hv hu), h, hc]
  linear_combination -hq' / 2
end Thermal.Stability.Rate
