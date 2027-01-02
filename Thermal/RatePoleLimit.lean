/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePoleTail

@[expose] public section

/-!
# An eventual estimate for both real poles

The bound works at any fixed exponent from zero to one. The constants
from integrating the shifted power may depend on this exponent.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {γ : ℝ}

theorem poleMass_bound (hν : ν.real Set.univ = 2 * π) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop,
      poleMass ν (width x) γ (south (width x)) ≤ C * scale γ x ∧
      poleMass ν (width x) γ (-south (width x)) ≤ C * scale γ x := by
  obtain ⟨_, C, T, _, hC, ht⟩ := overlap_bounds zero_lt_one (by norm_num : (0 : ℝ) < 5) γ
  refine ⟨64 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T, width_zero.eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 2)] with x hx hl
  have h := (pole_overlap hν hl.le hγ hg).trans
    (mul_le_mul_of_nonneg_left (ht x hx).2 (by norm_num))
  rw [poleMass_neg, mul_assoc]
  exact ⟨h, h⟩

end Thermal.Stability.Rate
