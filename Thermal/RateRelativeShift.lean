/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateRelativeLaw

@[expose] public section

/-!
# Prescribing the entropy of a shifted equilibrium
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ} {a : ℂ}

theorem prescribed_radius {x : ℝ} (hx : 0 < x) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ -log (1 - ‖a‖ ^ 2) = x := by
  let r := 1 - exp (-x)
  have hr : 0 ≤ r := sub_nonneg.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx)).le
  have hs : r < 1 := sub_lt_self _ (exp_pos _)
  refine ⟨(√r : ℝ), ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt hr]
  exact ⟨(sqrt_lt' one_pos).mpr (by simpa using hs), by rw [show 1 - r = exp (-x) by
    exact sub_sub_cancel _ _, log_exp, neg_neg]⟩

theorem prescribed_joint (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) {t : ℝ} (ht : 0 < t) :
    ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ), CircleData ν P ρ ∧
      deficit ν γ P ρ = 0 ∧ Stability.joint ν γ P = t ∧ (∫ z, ρ z • (z : ℂ) ∂ν) ≠ 0 := by
  have hc : 0 < (n : ℝ) := by positivity
  have hb := mul_pos hc (add_pos (sub_pos.mpr hg) (mul_pos hγ hc))
  have hx := div_pos ht hb
  obtain ⟨a, ha, he⟩ := prescribed_radius hx
  obtain ⟨P, d, hf⟩ := shifted_zero hν hn hγ ha
  refine ⟨P, _, d, hf, ?_, ?_⟩
  · rw [shifted_joint hν hn ha d hf, he, mul_div_cancel₀ _ hb.ne']
  intro hz
  have h := centred_minimizes hn ha (profile_of_law hn d) d.mass_eq hz
  rw [relative_same, shifted_marginal hν hn ha d, he] at h
  exact (mul_pos hc hx).not_ge h

end Thermal.Stability.Rate
