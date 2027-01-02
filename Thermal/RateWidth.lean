/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBranchMass

@[expose] public section

/-!
# Width and scale at large depth

Collect both angular moment bounds with the elementary width inequalities
used to apply them simultaneously.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {γ : ℝ}

theorem width_scale (γ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    width x ≤ scale γ x := by
  unfold scale
  split
  · rename_i h
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h.le hx])
  split
  · exact le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_right hx)
  · exact le_rfl

theorem eventual_poles {ν : Measure Circle} [ν.IsHaarMeasure]
    (hν : ν.real Set.univ = 2 * π) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in atTop,
      width x ≤ 1 / 2 ∧ width x ≤ scale γ x ∧
      poleMass ν (width x) γ (south (width x)) ≤ M * scale γ x ∧
      poleMass ν (width x) γ (-south (width x)) ≤ M * scale γ x := by
  obtain ⟨M, hM, hm⟩ := poleMass_bound hν hγ hg
  refine ⟨M, hM, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (0 : ℝ),
    width_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with x hx h₀ hv
  exact ⟨hv.le, width_scale γ h₀, hx⟩

end Thermal.Stability.Rate
