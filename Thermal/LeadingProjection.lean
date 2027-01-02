/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingAxis

@[expose] public section

/-!
# Projection of both groups with temperature-independent tolerance
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {m : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure]

private theorem small_projection_uniform (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ (I : Set Circle) (P : (Fin (m + 1) → Circle) → ℝ)
      (ρ u : Circle → ℝ) (p : ℝ), MeasurableSet I → CircleData ν P ρ →
      deficit ν γ P ρ ≤ threshold (m + 1) γ →
      (∫ x in badCount (m + 1) I, P x ∂configBase ν (m + 1)) = p →
      0 ≤ p → p ≤ 1 / 2 → p < δ →
      CircleData ν (retained p (badCount (m + 1) I) P) u →
      2 * γ * restrictedCost (law ν u) I ≤ ε / 2 →
      ∃ (f : (Fin 1 → Circle) → ℝ) (g : (Fin m → Circle) → ℝ),
        CircleData ν f (I.indicator u) ∧ CircleData ν g (Iᶜ.indicator u) ∧
        deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u) < ε ∧
        threshold (m + 1) γ + (deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u)) ≤
          deficit ν γ (retained p (badCount (m + 1) I) P) u + 2 * γ * restrictedCost (law ν u) I := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := threshold (m + 1))
    (fun y hy => (threshold_continuousAt _ hy.1).continuousWithinAt)
  obtain ⟨δ, hd, h⟩ := small_retention A (half_pos hε)
  refine ⟨δ, hd, ?_⟩
  rintro γ ⟨hγ, hg⟩ I P ρ u p hI d hf he hp hq hδ du hc
  have hl := (retained_bounds hν (Nat.succ_pos m) hγ hg d (measurable_badCount _ hI)
    he hp (by linarith only [hq]) du).1
  have ht : threshold (m + 1) γ ≤ A :=
    (le_abs_self _).trans (hA γ ⟨hγ.le, hg.le⟩)
  have hs := h p (deficit ν γ (retained p (badCount (m + 1) I) P) u +
    (A - threshold (m + 1) γ)) hp hq hδ (by
      linarith only [hl, hf, mul_nonneg hp (sub_nonneg.mpr ht)])
  obtain ⟨f, g, df, dg, hi⟩ := retained_split hm hγ.le d hI he du
  refine ⟨f, g, df, dg, ?_, ?_⟩
  · linarith only [hi, hc, hs]
  · linarith only [hi]

/-- The cut cost is bounded using the endpoint coefficient, independently of the parameter. -/
theorem select_projection_uniform {ε : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ (d : ℝ) (P : (Fin (m + 1) → Circle) → ℝ)
      (ρ : Circle → ℝ), 0 < d → d ≤ 1 → CircleData ν P ρ →
      deficit ν γ P ρ ≤ threshold (m + 1) γ →
      poolError ν m d ρ + (m + 1 : ℝ) * d < δ →
      ∃ t : ℝ, 3 / 4 ≤ t ∧ t ≤ 5 / 4 ∧
        let I := Metric.ball (1 : Circle) t
        let E := badCount (m + 1) I
        ∀ p : ℝ, (∫ x in E, P x ∂configBase ν (m + 1)) = p → 0 ≤ p → p < δ →
          projected ν γ ε (axisCharge m 1) d ρ I (retained p E P) := by
  have hC := axisCharge_pos m one_pos
  obtain ⟨δ, hδ, hq, hsmall⟩ := selected_constants (by positivity : 0 < (m + 1 : ℝ)) hC hε
  obtain ⟨η, hη, hproj⟩ := small_projection_uniform hν hm hε
  refine ⟨min δ η, lt_min hδ hη, (min_le_left _ _).trans hq, ?_⟩
  intro γ hG d P ρ hd hd' dr hf hj
  have hγ := hG.1
  have hg := hG.2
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
  have hx : 2 * γ * restrictedCost (law ν u) I ≤ axisCharge m 1 * axisMoment ν ρ := by
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * γ)).trans ?_
    unfold axisCharge
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by gcongr) (axisMoment_nonneg (profile_of_law hn dr))
  obtain ⟨ha, hl, hr⟩ := nominal_bounds m hν hd hd' ht ht'
    (du.density_integrable hn) (dr.density_integrable hn)
  have hJ : 0 ≤ poolError ν m d ρ := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨hb, hz⟩ := hsmall _ _ _ hJ hd.le (lt_min_iff.mp hj).1 (lt_min_iff.mp h).1
  have hw := hx.trans ((mul_le_mul_of_nonneg_left ha hC.le).trans hz)
  obtain ⟨f, g, df, dg, hs, hi⟩ := hproj γ hG I P ρ u p hI dr hf he hp hhalf (lt_min_iff.mp h).2 du hw
  have hb' := (add_le_add (add_le_add hv le_rfl) le_rfl).trans hb
  exact ⟨u, f, g, du, df, dg, hl.trans hb', hr.trans hb', hs, hi.trans (add_le_add le_rfl hx)⟩

end Thermal.Stability.Rate.Leading
