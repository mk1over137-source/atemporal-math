/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventModel

@[expose] public section

/-!
# A uniform cut giving two small deficits and two nearby intensities
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem select_projection {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ ε : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ (d : ℝ) (P : (Fin (m + 1) → Circle) → ℝ)
      (ρ : Circle → ℝ), 0 < d → d ≤ 1 → CircleData ν P ρ →
      deficit ν γ P ρ ≤ threshold (m + 1) γ →
      poolError ν m d ρ + (m + 1 : ℝ) * d < δ →
      ∃ t : ℝ, 3 / 4 ≤ t ∧ t ≤ 5 / 4 ∧
        let I := Metric.ball (1 : Circle) t
        let E := badCount (m + 1) I
        ∀ p : ℝ, (∫ x in E, P x ∂configBase ν (m + 1)) = p → 0 ≤ p → p < δ →
          projected ν γ ε (axisCharge m γ) d ρ I (retained p E P) := by
  have hC := axisCharge_pos m hγ
  obtain ⟨δ, hδ, hq, hsmall⟩ := selected_constants (by positivity : 0 < (m + 1 : ℝ)) hC hε
  obtain ⟨η, hη, hproj⟩ := small_projection hν hm hγ hg hε
  refine ⟨min δ η, lt_min hδ hη, (min_le_left _ _).trans hq, ?_⟩
  intro d P ρ hd hd' dr hf hj
  have hn := Nat.succ_pos m
  obtain ⟨t, ht, ht', hcut⟩ := select_axis_cost (profile_of_law hn dr)
  refine ⟨t, ht, ht', ?_⟩
  intro I E p he hp h
  have hI : MeasurableSet I := Metric.isOpen_ball.measurableSet
  have hE : MeasurableSet E := measurable_badCount _ hI
  have hhalf := (lt_min_iff.mp h).1.le.trans hq
  have hlt : p < 1 := by linarith only [hhalf]
  obtain ⟨u, du⟩ := retained_data hn dr hE he hp hlt
  have hv := (retained_bounds hν hn hγ hg dr hE he hp hlt du).2
  have hc := hcut u p hhalf (retained_le hn dr hE he hp hlt du)
  rw [dr.mass_eq] at hc
  push_cast at hc hv
  have hx : 2 * γ * restrictedCost (law ν u) I ≤ axisCharge m γ * axisMoment ν ρ := by
    unfold axisCharge
    rw [mul_assoc (2 * γ)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  obtain ⟨ha, hl, hr⟩ := nominal_bounds m hν hd hd' ht ht'
    (du.density_integrable hn) (dr.density_integrable hn)
  have hJ : 0 ≤ poolError ν m d ρ := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨hb, hz⟩ := hsmall _ _ _ hJ hd.le (lt_min_iff.mp hj).1 (lt_min_iff.mp h).1
  have hw := hx.trans ((mul_le_mul_of_nonneg_left ha hC.le).trans hz)
  obtain ⟨f, g, df, dg, hs, hi⟩ := hproj I P ρ u p hI dr hf he hp hhalf (lt_min_iff.mp h).2 du hw
  have hb' := (add_le_add (add_le_add hv le_rfl) le_rfl).trans hb
  exact ⟨u, f, g, du, df, dg, hl.trans hb', hr.trans hb', hs, hi.trans (add_le_add le_rfl hx)⟩
end Thermal.Stability.Rate
