/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCommon

@[expose] public section

/-!
# A common marginal entropy budget

Except for the scalar angular normalization the joint entropy is affine
in the parameter. Interpolate the two endpoint bounds before centring.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- Uniform across the closed parameter interval. The hypotheses on the
law are exactly those in the pointwise marginal budget. -/
theorem marginal_budget_uniform (ν : Measure Circle) [ν.IsHaarMeasure]
    {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, ∀ γ ∈ Icc (0 : ℝ) 1, ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → marginal ν n ρ ≤ Stability.joint ν γ P + B := by
  obtain ⟨A, _, hA⟩ := marginal_budget ν hn (γ := 0) le_rfl
  obtain ⟨D, _, hD⟩ := marginal_budget ν hn zero_le_one
  let f (γ : ℝ) :=
    (1 - γ) * (A + angleCost n 0) + γ * (D + angleCost n 1) - angleCost n γ
  have hf : ContinuousOn f (Icc 0 1) := by
    intro γ hγ
    have hl : ContinuousAt (fun y => (1 - y) * (A + angleCost n 0) +
        y * (D + angleCost n 1)) γ := by fun_prop
    exact (hl.sub (angleCost_continuousAt n hγ.1)).continuousWithinAt
  obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨B, ?_⟩
  intro γ hγ P ρ d
  have h₀ := mul_le_mul_of_nonneg_left (hA _ _ d) (sub_nonneg.mpr hγ.2)
  have h₁ := mul_le_mul_of_nonneg_left (hD _ _ d) hγ.1
  have h := (le_abs_self _).trans (show |f γ| ≤ B by simpa using hb γ hγ)
  dsimp only [Stability.joint, f] at h₀ h₁ h ⊢
  linarith only [h₀, h₁, h]

end Thermal.Stability.Rate.Leading
