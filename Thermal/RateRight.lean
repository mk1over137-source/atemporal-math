/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateLeft

@[expose] public section

/-!
# A global product bound above the transition
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}

theorem half_product_bound (hν : ν.real Set.univ = 2 * π) (hn : 2 ≤ n)
    (hγ : 1 / 2 < γ) (hg : γ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      admissible ν P ρ → deficit ν γ P ρ < threshold n γ →
      (threshold n γ - deficit ν γ P ρ) * exp (Stability.joint ν γ P / 2) ≤ B := by
  have hp : 0 < γ := by linarith
  obtain ⟨_, C, T, _, hC, h⟩ := endpoint_proved ν hν n γ hn hp hg
  refine ⟨max C (threshold n γ * exp (T / 2)), hC.trans_le (le_max_left _ _), ?_⟩
  intro P ρ d hf
  let K := Stability.joint ν γ P
  rcases le_or_gt T K with ht | ht
  · have hm : threshold n γ - deficit ν γ P ρ ∈ gaps ν n γ K :=
      ⟨P, ρ, d, le_rfl, sub_pos.mpr hf, rfl⟩
    obtain ⟨-, hb, -, hu⟩ := h K ht
    have ha := mul_le_mul_of_nonneg_right ((le_csSup hb hm).trans hu) (exp_pos (K / 2)).le
    rw [mul_assoc, scale_exp_half, ite_eq_right (not_lt.mpr hγ.le),
      ite_eq_right hγ.ne', mul_one] at ha
    exact ha.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  exact mul_le_mul (sub_le_self _ (d.1.nonneg hν hp hg (by omega)))
    (exp_le_exp.mpr (div_le_div_of_nonneg_right ht.le (by norm_num))) (exp_pos _).le
    (threshold_pos hp hg hn).le
end Thermal.Stability.Rate
