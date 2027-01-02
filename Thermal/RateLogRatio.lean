/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMixGain

@[expose] public section

/-!
# The exact reference profile and a branch upper estimate

Keep only the gain from the first coordinate when comparing with the
weight. On the given common intensity both comparison penalties vanish.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m n : ℕ} {a b : ℂ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]

theorem own_weight (hn : 0 < n) (γ : ℝ)
    {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ} (d : CircleData ν P ρ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let J := weight (n := n) ν γ ρ ρ
    Integrable (fun x => P x * log (P x / J x)) μ ∧
      (∫ x, P x * log (P x / J x) ∂μ) = deficit ν γ P ρ := by
  have h := profile_of_law hn d
  have r : LogReference ν ρ ρ := ⟨d.hρ, d.h0, fun _ ht => ht, d.hS⟩
  obtain ⟨_, hi, he⟩ := gibbs_identity γ hn d h r
  refine ⟨hi, he.trans ?_⟩
  rw [(relative_eq d.h0 (ae_of_all _ r.support) d.hS d.hS).2, differenceEnergy]
  ring

theorem log_branch_bound (hν : ν.real Set.univ = 2 * π) (i : Fin (m + 1))
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    {x : Fin (m + 1) → Circle} (hx : Function.Injective x) :
    log (joint i a hb γ x / weight ν γ (pool m a b) (pool m a b) x) ≤
      threshold (m + 1) γ + log (m + 1 : ℕ) - log (crossProduct i a b γ x) -
        (1 - γ) * poolGain m a b (x i) := by
  have hp := pool_pos m ha hb (x i)
  have hr := div_pos hp (poissonP_pos ha (x i))
  have hc := crossProduct_pos ha hb i γ hx
  have hJ := joint_pos i ha hb γ (others_injective i hx)
  have ht := branchCoeff_pos m γ
  have h₁ := mul_pos ht hJ
  have h₂ := mul_pos h₁ hc
  have h₃ := rpow_pos_of_pos hr (1 - γ)
  have hw := weight_lower hν ha hb i hγ hg hx hp.le le_rfl
  have he := log_le_log (mul_pos h₂ h₃) hw
  rw [log_mul h₂.ne' h₃.ne', log_mul h₁.ne' hc.ne', log_mul ht.ne' hJ.ne',
    branchCoeff_log, log_rpow hr] at he
  rw [log_div hJ.ne' ((mul_pos h₂ h₃).trans_le hw).ne', poolGain]
  linarith only [he]

end Thermal.Stability.Rate
