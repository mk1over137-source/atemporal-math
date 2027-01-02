/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountEstimate

@[expose] public section

/-!
# Approximation at any prescribed accuracy
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem fit_at_accuracy {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ ε : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) (hγ : 0 < γ) (hg : γ < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : (Fin n → Circle) → ℝ) (u : Circle → ℝ),
      CircleData ν P u → deficit ν γ P u < δ → ∃ a : ℂ, ‖a‖ < 1 ∧
        (∫ z, |u z - n * poissonP a z| ∂ν) < ε := by
  obtain ⟨c, hc, h⟩ := group_fit hν hn hγ hg
  have h₀ : 0 < (4 : ℝ) * n := by positivity
  refine ⟨min c (c * ε ^ 2 / (4 * n)), by positivity, ?_⟩
  intro P u d hf
  obtain ⟨a, ha, -, he, hx⟩ := h P u d (lt_min_iff.mp hf).1
  refine ⟨a, ha, ?_⟩
  have hk := (lt_div_iff₀ h₀).mp (lt_min_iff.mp hf).2
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [mul_le_mul_of_nonneg_left hx hc.le, mul_le_mul_of_nonneg_right he h₀.le, hk]
end Thermal.Stability.Rate
