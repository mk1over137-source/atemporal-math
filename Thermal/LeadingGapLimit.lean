/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFixedEscape

@[expose] public section

/-!
# Persistence of the qualitative bound at the limiting temperature
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ x : ℕ → ℝ} {g η : ℝ}

private theorem tilt_fraction (q : ℝ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * q < η / 2 := by
  let u (j : ℕ) := 1 / (j + 1 : ℝ)
  have h : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := h.mul_const q
  rw [zero_mul] at hs
  obtain ⟨j, hj, hk⟩ := ((h.eventually_lt_const zero_lt_one).and
    (hs.eventually_lt_const (half_pos hη))).exists
  exact ⟨u j, by unfold u; positivity, hj, hk⟩

theorem keep_slack (hν : ν.real univ = 2 * π) (hn : 0 < n) (hg : 0 < g) (hg' : g < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ), CircleData ν P ρ →
      threshold n g - deficit ν g P ρ ≤ η / 2 →
      threshold n (γ j) - deficit ν (γ j) P ρ ≤ η := by
  obtain ⟨t, ht, hu, he⟩ := tilt_fraction (threshold n g) hη
  let v j := (γ j - (1 - t) * g) / t
  have hv : Tendsto v atTop (𝓝 g) := by
    have h := (hγ.sub_const ((1 - t) * g)).div_const t
    rwa [show (g - (1 - t) * g) / t = g by field_simp; ring] at h
  have h₀ := (threshold_continuousAt n hg.le).tendsto.comp hγ
  have h₁ := (dysonCost_continuousAt n hg.le).tendsto
  have h₂ := (((h₀.sub_const ((1 - t) * threshold n g)).sub (h₁.comp hγ)).add_const
    ((1 - t) * dysonCost n g)).add ((h₁.comp hv).const_mul t)
  rw [show threshold n g - (1 - t) * threshold n g - dysonCost n g +
    (1 - t) * dysonCost n g + t * dysonCost n g = t * threshold n g by ring] at h₂
  filter_upwards [h₂.eventually_lt_const he, hv.eventually (Ioo_mem_nhds hg hg')]
    with j hj hk P ρ d h
  have h₃ := escape_interpolation (g := g) (d.nonneg hν hk.1 hk.2 hn) ht.le
  dsimp only [Function.comp_apply] at h₃ hj
  rw [show (1 - t) * g + t * v j = γ j by unfold v; field_simp; ring] at h₃
  refine h₃.trans ?_
  linarith only [hj, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu.le), mul_pos ht hη]

end Thermal.Stability.Rate.Leading
