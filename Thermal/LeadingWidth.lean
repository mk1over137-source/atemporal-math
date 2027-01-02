/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBetween
public import Thermal.LeadingUnitPrice
public import Thermal.LeadingTransition

@[expose] public section

/-!
# Width and exceptional masses compared to the profile
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

/-- The comparison scale along a sequence of selected cuts. -/
def budget (γ : ℕ → ℝ) (w : ℕ → Window m) (j : ℕ) :=
  profile (m + 1) (γ j) (w j).x

theorem budget_pos (hm : 0 < m) (hg : 0 < g) (hl : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop) :
    ∀ᶠ j in atTop, 0 < budget γ w j := by
  filter_upwards [hγ.eventually (Ioo_mem_nhds hg hl), hx.eventually (eventually_gt_atTop 0)]
    with j hj hj'
  exact profile_pos (by omega) hj.1.le hj.2 hj'

theorem width_budget (hm : 0 < m) (hg : 0 < g) (hl : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop) :
    ∃ C > (0 : ℝ), ∀ᶠ j in atTop, width (w j).x ≤ C * budget γ w j := by
  have hn : 2 ≤ m + 1 := by omega
  have hp := budget_pos hm hg hl hγ hx
  rcases le_or_gt g (1 / 2) with h | h
  · have he := width_div_profile hn hg.le h hγ hx (hγ.eventually (le_mem_nhds hg))
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hp, he.eventually (gt_mem_nhds zero_lt_one)] with j hj he'
    exact (div_le_iff₀ hj).mp he'.le
  have hb := belt_pos hn h hl
  have he := (profile_div_width (m + 1) h hγ hx).inv₀ hb.ne'
  refine ⟨_, add_pos (inv_pos.mpr hb) one_pos, ?_⟩
  filter_upwards [hp, he.eventually (gt_mem_nhds (lt_add_one _))] with j hj he'
  rw [inv_div] at he'
  exact (div_le_iff₀ hj).mp he'.le

theorem unit_budget (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hl : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j)) :
    ∃ C > (0 : ℝ), ∀ᶠ j in atTop,
      unitMass ν m (w j).x (w j).E ≤ C * budget γ w j := by
  obtain ⟨A, ha, a⟩ := unit_cap_price hν m
  obtain ⟨D, hd, d⟩ := width_budget hm hg hl hγ hx
  refine ⟨A * D, by positivity, ?_⟩
  filter_upwards [hx.eventually a, d] with j aj dj
  rw [mul_assoc]
  exact (aj _ (s j).ht).trans (mul_le_mul_of_nonneg_left dj ha.le)

end Thermal.Stability.Rate.Leading
