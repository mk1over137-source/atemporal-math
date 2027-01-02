/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularShift

@[expose] public section

/-!
# The real shift that centres an interval in the disk
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem radial_balance {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ pole r t = r := by
  let f : ℝ → ℝ := fun r => 2 * r - t * (1 + r ^ 2)
  have h : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 ≤ 0 := by simpa [f] using ht
  have h₁ : 0 ≤ f t := by
    have he : 0 ≤ t * (1 - t ^ 2) := mul_nonneg ht
      (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ ht hu.le 2))
    unfold f
    linarith only [he]
  obtain ⟨r, ⟨hr, hs⟩, he⟩ := intermediate_value_Icc ht h.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f t) from ⟨h₀, h₁⟩)
  have h' := hs.trans_lt hu
  have hr' : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr]; exact h'
  have ht' : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht]; exact hu
  refine ⟨r, hr, h', ?_⟩
  rw [pole, div_eq_iff (pole_den hr' ht'), Complex.conj_ofReal]
  have he' : t - r = r * (1 - t * r) := by
    unfold f at he
    linarith only [he]
  exact_mod_cast he'
end Thermal.Stability.Rate
