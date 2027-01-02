/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBelowScale

@[expose] public section

/-!
# Sharp price of the selected exceptional occupation
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

/-- The tilt comparison on the original exceptional event retains the
nominal coefficient. All fixed multiples of its unit mass disappear. -/
theorem below_cap (a : Track ν γ w g c L C) (hg : g ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, capMass ν m (γ j) (w j).x (w j).t (w j).ρ ≤
      (1 + ε) * budget γ w j := by
  obtain ⟨R, hR, hr⟩ := below_factor m (half_pos hε)
  have ht := div_pos (half_pos hε) a.hC
  obtain ⟨D, _, hd⟩ := unit_cap_price a.mass m
  obtain ⟨A, hA, ha⟩ := selected_tilt a.mass a.hm (half_pos a.hg) hR ht
  filter_upwards [a.factor hR, a.small, a.depth.eventually hd,
    a.param.eventually (Icc_mem_nhds (half_lt_self a.hg) a.hl), below_nominal a hg hr (A * D)]
    with j hj hs hu hp hn
  have h₁ := ha (a.sel j) hp.1 hp.2 hR.le hj.bound (w j).E (w j).meas
  have h₂ : A * unitMass ν m (w j).x (w j).E ≤ A * D * width (w j).x := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu _ (a.sel j).ht) hA.le
  have h₃ := mul_le_mul_of_nonneg_left hs ht.le
  rw [← mul_assoc, div_mul_cancel₀ _ a.hC.ne'] at h₃
  refine h₁.trans ?_
  change (R * R) ^ (m + 1) * capMass ν m (γ j) (w j).x (w j).t (balancedPool m (w j).x) + _ ≤ _
  linarith only [h₂, h₃, hn]

end Thermal.Stability.Rate.Leading
