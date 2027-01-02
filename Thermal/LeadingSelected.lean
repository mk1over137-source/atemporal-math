/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingGroupFit
public import Thermal.LeadingProjection

@[expose] public section

/-!
# Two estimates for the main-event deficit at the same cut
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

/-- Retain both the axis cost and the absorbed fit cost, along with the exact
entropy decomposition. The constants work on the entire compact interval. -/
theorem selected_fit_compact {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {l r : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hl : 0 < l) (hr : r < 1) :
    ∃ c L δ : ℝ, 0 < c ∧ 0 < L ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
    ∀ γ ∈ Icc l r, ∀ (d : ℝ) (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      0 < d → d ≤ 1 → CircleData ν P ρ → deficit ν γ P ρ ≤ threshold (m + 1) γ →
      poolError ν m d ρ + (m + 1 : ℝ) * d < δ →
      ∃ t : ℝ, 3 / 4 ≤ t ∧ t ≤ 5 / 4 ∧
        let I := Metric.ball (1 : Circle) t
        let E := badCount (m + 1) I
        ∀ p : ℝ, (∫ x in E, P x ∂configBase ν (m + 1)) = p → 0 ≤ p → p < δ →
          ∃ (u : Circle → ℝ) (H : ℝ) (a b : ℂ), CircleData ν (retained p E P) u ∧
            0 ≤ H ∧ H ≤ 1 / 64 ∧ ‖a‖ < 1 ∧ ‖b‖ < 1 ∧
            ‖pole (-south d) a‖ ≤ 1 / 2 ∧ ‖pole (south d) b‖ ≤ 1 / 2 ∧
            pairFit ν m u a b H ∧
            relative ν (I.indicator u) (poissonP a) +
              relative ν (Iᶜ.indicator u) (fun z => m * poissonP b z) = H ∧
            threshold (m + 1) γ ≤
              deficit ν γ (retained p E P) u + axisCharge m 1 * axisMoment ν ρ ∧
            threshold (m + 1) γ + c * H ≤
              deficit ν γ (retained p E P) u + L * (d + p) := by
  obtain ⟨k, hk, fit⟩ := fit_groups_compact hν hm hl hr
  obtain ⟨L, hL, pay⟩ := pay_moment hk (axisCharge_pos m one_pos) (by positivity : 0 < (m + 1 : ℝ))
  obtain ⟨δ, hδ, hq, select⟩ := select_projection_uniform hν hm (by positivity : 0 < k / 64)
  refine ⟨k / 2, L, δ, half_pos hk, hL, hδ, hq, ?_⟩
  intro γ hγ d P ρ hd hd' dr hf hj
  obtain ⟨t, ht, ht', h⟩ := select γ ⟨hl.trans_le hγ.1, hγ.2.trans_lt hr⟩ d P ρ hd hd' dr hf hj
  refine ⟨t, ht, ht', ?_⟩
  intro I E p he hp hp'
  obtain ⟨u, f, g, du, df, dg, hl, hr, hs, hi⟩ := h p he hp hp'
  have hb := south_interior hd hd'
  have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
  obtain ⟨H, a, b, hH, hH', h₁, h₂, h₃, h₄, hfit, hcost, hsum⟩ :=
    fit γ hγ f g u _ _ _ _ df dg (indicator_split ν _ u) ha hb hl hr hs
  refine ⟨u, H, a, b, du, hH, hH', h₁, h₂, h₃, h₄, hfit, hsum, ?_, ?_⟩
  · exact (le_add_of_nonneg_right ((mul_nonneg hk.le hH).trans hcost)).trans hi
  refine pay _ _ _ _ _ _ hd.le hp ?_ ((add_le_add le_rfl hcost).trans hi)
  have hn := Nat.succ_pos m
  have hE : MeasurableSet E := measurable_badCount _ Metric.isOpen_ball.measurableSet
  have hu := retained_le hn dr hE he hp (by linarith only [hp', hq]) du
  intro s hs'
  exact hfit.full_moment hν hm (profile_of_law hn du) (dr.density_integrable hn)
    du.mass_eq dr.mass_eq hp hu h₁ h₂ hd hd' h₃ h₄ hs'

end Thermal.Stability.Rate.Leading
