/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactMass

@[expose] public section

/-!
# One radius before conditioning
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem reliable_of_axis {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} (hn : 0 < n)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → axisReady ν P ρ δ → reliableCut ν P η := by
  have hN : 0 < (128 : ℝ) * n := by positivity
  refine ⟨min (1 / 2) (min η (η / (128 * n))), by positivity, ?_⟩
  rintro P ρ d ⟨hm, hc⟩
  obtain ⟨t, ht, ht', h⟩ := select_axis_cost (profile_of_law hn d)
  obtain ⟨k, l, hkl, hk, hl, hi⟩ := hc t ht ht'
  let I := Metric.ball (1 : Circle) t
  have hI : MeasurableSet I := measurableSet_ball
  have hE := (measurable_countSet n k hI).compl
  let p := ∫ x in (countSet n k I)ᶜ, P x ∂configBase ν n
  have hp : 0 ≤ p := integral_nonneg d.hp
  have hq : p < 1 / 2 := (lt_min_iff.mp hi).1
  have hp' : p < 1 := by linarith only [hq]
  obtain ⟨u, du⟩ := retained_data hn d hE (rfl : _ = p) hp hp'
  refine ⟨k, l, I, p, u, hkl, hk, hl, hI, rfl, hp, hp',
    (lt_min_iff.mp (lt_min_iff.mp hi).2).1, du, ?_⟩
  have hu := h u p hq.le (retained_le hn d hE rfl hp hp' du)
  rw [d.mass_eq] at hu
  apply hu.trans_lt
  rw [mul_comm]
  exact (lt_div_iff₀ hN).mp (lt_min_iff.mp (lt_min_iff.mp hm).2).2
end Thermal.Stability.Rate
