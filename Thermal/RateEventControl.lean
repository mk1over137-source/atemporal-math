/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventTransfer

@[expose] public section

/-!
# Uniform fitted centres and the paid deficit at the selected cut
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem selected_fit {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1) :
    ∃ c L δ : ℝ, 0 < c ∧ 0 < L ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
    ∀ (d : ℝ) (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      0 < d → d ≤ 1 → CircleData ν P ρ → deficit ν γ P ρ ≤ threshold (m + 1) γ →
      poolError ν m d ρ + (m + 1 : ℝ) * d < δ →
      ∃ t : ℝ, 3 / 4 ≤ t ∧ t ≤ 5 / 4 ∧
        let E := badCount (m + 1) (Metric.ball (1 : Circle) t)
        ∀ p : ℝ, (∫ x in E, P x ∂configBase ν (m + 1)) = p → 0 ≤ p → p < δ →
          ∃ H : ℝ, 0 ≤ H ∧ H ≤ 1 / 64 ∧ retainedFit ν γ c L d H p (retained p E P) := by
  obtain ⟨k, hk, fit⟩ := fit_groups hν hm hγ hg
  obtain ⟨L, hL, pay⟩ := pay_moment hk (axisCharge_pos m hγ) (by positivity : 0 < (m + 1 : ℝ))
  obtain ⟨δ, hδ, hq, select⟩ := select_projection hν hm hγ hg (by positivity : 0 < k / 64)
  refine ⟨k / 2, L, δ, half_pos hk, hL, hδ, hq, ?_⟩
  intro d P ρ hd hd' dr hf hj
  obtain ⟨t, ht, ht', h⟩ := select d P ρ hd hd' dr hf hj
  refine ⟨t, ht, ht', ?_⟩
  intro E p he hp hp'
  obtain ⟨u, f, g, du, df, dg, hl, hr, hs, hi⟩ := h p he hp hp'
  have hb := south_interior hd hd'
  have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
  obtain ⟨H, a, b, hH, hH', h₁, h₂, h₃, h₄, hfit, hcost⟩ :=
    fit f g u _ _ _ _ df dg (indicator_split ν _ u) ha hb hl hr hs
  refine ⟨H, hH, hH', retainedFit.of_one du h₁ h₂ h₃ h₄ hfit ?_⟩
  refine pay _ _ _ _ _ _ hd.le hp ?_ ((add_le_add le_rfl hcost).trans hi)
  have hn := Nat.succ_pos m
  have hE : MeasurableSet E := measurable_badCount _ Metric.isOpen_ball.measurableSet
  have hu := retained_le hn dr hE he hp (by linarith only [hp', hq]) du
  intro s hs'
  exact hfit.full_moment hν hm (profile_of_law hn du) (dr.density_integrable hn)
    du.mass_eq dr.mass_eq hp hu h₁ h₂ hd hd' h₃ h₄ hs'
end Thermal.Stability.Rate
