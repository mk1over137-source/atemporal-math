/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEscape

@[expose] public section

/-!
# Only qualitative escape is needed for centring the trials
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {n : ℕ} {g t : ℝ}

theorem fixed_escape [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) (hn : 2 ≤ n) (hg : 0 < g) (hg' : g < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, ∀ P : (Fin n → Circle) → ℝ, ∀ ρ : Circle → ℝ, admissible ν P ρ →
      T ≤ Stability.joint ν g P → threshold n g - deficit ν g P ρ ≤ ε := by
  obtain ⟨_, C, T, -, _, k⟩ := endpoint_proved ν hν n g hn hg hg'
  have hl : Tendsto (scale g) atTop (𝓝 0) := by
    apply ((scale_decay hg).div_atTop tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact mul_div_cancel_right₀ _ hu.ne'
  have hc := hl.const_mul C
  rw [mul_zero] at hc
  obtain ⟨t, ht, hc'⟩ := ((eventually_ge_atTop T).and (hc.eventually_lt_const he)).exists
  refine ⟨t, ?_⟩
  intro P ρ d hj
  rcases le_or_gt (threshold n g - deficit ν g P ρ) 0 with h | h
  · exact h.trans he.le
  obtain ⟨-, hb, -, hu⟩ := k t ht
  exact (le_csSup hb (show _ ∈ gaps ν n g t from ⟨P, ρ, d, hj, h, rfl⟩)).trans (hu.trans hc'.le)

/-- Interpolate toward a nearby nonnegative deficit. The second parameter
remains interior on both sides of the limiting exponent. -/
theorem escape_interpolation {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ} {v : ℝ}
    (h : 0 ≤ deficit ν v P ρ) (ht : 0 ≤ t) :
    let u := (1 - t) * g + t * v
    threshold n u - deficit ν u P ρ ≤
      (1 - t) * (threshold n g - deficit ν g P ρ) +
      (threshold n u - (1 - t) * threshold n g - dysonCost n u +
        (1 - t) * dysonCost n g + t * dysonCost n v) := by
  intro u
  have hr : deficit ν u P ρ - dysonCost n u =
      (1 - t) * (deficit ν g P ρ - dysonCost n g) + t * (deficit ν v P ρ - dysonCost n v) := by
    unfold u deficit
    ring
  linarith only [hr, mul_nonneg ht h]

end Thermal.Stability.Rate.Leading
