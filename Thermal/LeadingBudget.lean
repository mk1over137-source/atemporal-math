/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingAbsorb

@[expose] public section

/-!
# The fit and the exceptional probability have the matched order
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

theorem fit_budget (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hl : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j))
    (hc : 0 < c) (hL : 0 < L) :
    ∃ C > (0 : ℝ), ∀ᶠ j in atTop, (w j).H + (w j).p ≤ C * budget γ w j := by
  obtain ⟨D, hd, d⟩ := rough_bounded ν m c L hg hγ
  obtain ⟨T, ht, t⟩ := unit_budget hν hm hg hl hγ hx s
  obtain ⟨X, hx', f⟩ := cap_budget hν hm hg hl hγ hx s
  obtain ⟨W, hw, hw'⟩ := width_budget hm hg hl hγ hx
  obtain ⟨A, ha, h⟩ := selected_tilt hν hm (half_pos hg) one_lt_two
    (div_pos hc (mul_pos two_pos hd))
  let R := ((2 : ℝ) * 4) ^ (m + 1)
  have hr : 0 < R := by unfold R; positivity
  refine ⟨2 * (L * W + D * (R * X + A * T)) / c, by positivity, ?_⟩
  filter_upwards [d, t, f, hw', hγ.eventually (Ioo_mem_nhds (half_lt_self hg) hl)]
    with j dj tj fj wj gj
  have hz := h (s j) gj.1.le gj.2.le (by norm_num : (1 : ℝ) ≤ 4)
    (s j).four.bound (w j).E (w j).meas
  refine absorb hc hd ha.le hr.le tj fj hz ?_
  have hp := (s j).rough_price hν hm ((half_pos hg).trans gj.1) gj.2
  have hn : 0 ≤ capMass ν m (γ j) (w j).x (w j).t (w j).ρ :=
    integral_nonneg (balancedW_nn ν m (γ j) (w j).x (s j).data.h0)
  rw [mul_assoc L]
  exact hp.trans (add_le_add (mul_le_mul_of_nonneg_left wj hL.le)
    (mul_le_mul_of_nonneg_right dj hn))

end Thermal.Stability.Rate.Leading
