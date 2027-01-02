/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingNarrowMoment

@[expose] public section

/-!
# An aperture-dependent bound for the recut law
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}

/-- A fitted law loses an angular width times a small cap volume. Excess
mass pays at most the squared aperture, including after conditioning. -/
theorem narrow_bound (hν : ν.real univ = 2 * π) (hm : 0 < m) :
    ∃ A > (0 : ℝ), ∀ {γ c L δ : ℝ} {w : Window m}, Selected ν γ c L w →
      width w.x ≤ 1 / 2 → δ ≤ 1 / 2 → 0 < γ → γ < 1 →
      ∀ {q : ℝ} {u : Circle → ℝ},
        (∫ y in (⋃ i, narrowCap δ i)ᶜ, w.P y ∂configBase ν (m + 1)) = q →
        0 ≤ q → q ≤ 1 / 2 → CircleData ν (retained q (⋃ i, narrowCap δ i)ᶜ w.P) u →
        2 * γ * restrictedCost (law ν u) (Metric.ball (1 : Circle) δ) ≤
          32 * ((m + 1 : ℕ) : ℝ) * (16 * capRemainder ν m δ * width w.x +
            2 * δ ^ 2 * (A * (w.H + w.p))) := by
  obtain ⟨A, hA, ho⟩ := overflow hν hm (by norm_num : (1 : ℝ) < 2)
  refine ⟨A, hA, ?_⟩
  intro γ c L δ w s hx hδ hg hu q u he hq hq' du
  obtain ⟨U, hU, hb, hu'⟩ := ho s
  have hk := retained_le (Nat.succ_pos m) s.data (narrow_union_measurable _ _).compl he hq
    (by linarith only [hq']) du
  have hd : ∀ᵐ z ∂ν, u z ≤ 2 * w.ρ z := by
    filter_upwards [hk] with z hz
    linarith only [hz, mul_le_mul_of_nonneg_right hq' (du.h0 z)]
  have d := profile_of_law (Nat.succ_pos m) du
  have h₁ := narrow_axis s hx hU hu' d (narrow_support s.data he du) hd
  have h₂ := narrow_cross d hδ (narrow_law_support s.data he du)
  rw [du.mass_eq] at h₂
  have hh := h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 2 * δ ^ 2)))
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2 * γ)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul ?_ hh (axisMoment_nonneg d) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (m + 1))]

end Thermal.Stability.Rate.Leading
