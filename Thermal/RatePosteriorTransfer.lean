/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorMoment

@[expose] public section

/-!
# Comparing every second cut with a first split
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem split_bounds {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {d p : ℝ}
    {S : Set Circle} {P : (Fin (m + 1) → Circle) → ℝ} {ρ u : Circle → ℝ}
    (hν : ν.real Set.univ = 2 * π) (hd : 0 < d) (hd' : d ≤ 1) (dr : CircleData ν P ρ)
    (hS : MeasurableSet S) (he : (∫ x in badCount (m + 1) S, P x ∂configBase ν (m + 1)) = p)
    (hp : 0 ≤ p) (hq : p < 1) (du : CircleData ν (retained p (badCount (m + 1) S) P) u) :
    poolError ν m d ρ ≤ 2 * (m + 1 : ℝ) * p + splitError ν m d S u ∧
    ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 →
      (∫ x in badCount (m + 1) (Metric.ball (1 : Circle) t), P x ∂configBase ν (m + 1)) ≤
        p + splitError ν m d S u + 4 * (m + 1 : ℝ) * d := by
  have hn := Nat.succ_pos m
  have hu := du.density_integrable hn
  constructor
  · have hr := dr.density_integrable hn
    have hv := retention_distance hu hr du.h0 du.mass_eq dr.mass_eq hp
      (retained_le hn dr (measurable_badCount _ hS) he hp hq du)
    push_cast at hv
    have hb := south_interior hd hd'
    have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
    unfold poolError
    simp_rw [pool_eq]
    exact (combine_error hS hu hr (poissonP_int ha) ((poissonP_int hb).const_mul (m : ℝ))).trans
      (add_le_add hv le_rfl)
  intro t ht ht'
  have hi : MeasurableSet (Metric.ball (1 : Circle) t) := Metric.isOpen_ball.measurableSet
  rw [add_assoc]
  exact (count_transfer hn dr hS hi he hp hq du).trans
    (add_le_add le_rfl (first_switch m hν hd hd' ht ht' hS hu))
end Thermal.Stability.Rate
