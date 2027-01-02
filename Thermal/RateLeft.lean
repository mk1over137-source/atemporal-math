/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGapTail

@[expose] public section

/-!
# Large actual products through the transition
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}

theorem half_product_large (hν : ν.real Set.univ = 2 * π) (hn : 2 ≤ n)
    (hγ : 0 < γ) (hg : γ ≤ 1 / 2) (B T : ℝ) :
    ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ), admissible ν P ρ ∧
      deficit ν γ P ρ < threshold n γ ∧ T ≤ Stability.joint ν γ P ∧
      B < (threshold n γ - deficit ν γ P ρ) * exp (Stability.joint ν γ P / 2) := by
  obtain ⟨c, S, hc, h⟩ := lower_through_half hν hn hγ hg
  obtain ⟨t, ht, hb⟩ := scale_exp_large hg hc B (max S T)
  obtain ⟨hs, ht'⟩ := max_le_iff.mp ht
  obtain ⟨g, ⟨P, ρ, d, hk, hpos, rfl⟩, hlow⟩ := (h t hs).2.2.1
  refine ⟨P, ρ, d, sub_pos.mp hpos, ht'.trans hk, hb.trans_le ?_⟩
  exact mul_le_mul hlow (exp_le_exp.mpr (by linarith only [hk])) (exp_pos _).le hpos.le
end Thermal.Stability.Rate
