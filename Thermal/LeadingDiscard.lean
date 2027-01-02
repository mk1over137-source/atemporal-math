/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDiscardBelt
public import Thermal.LeadingDiscardUnit

@[expose] public section

/-!
# Mass of a discarded assignment under the unit-exponent density
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {w : ℕ → Window m}
    {γ : ℕ → ℝ} {c L δ : ℝ}

theorem discard_unit_price (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (hw : ∀ j, Selected ν (γ j) c L (w j)) (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ D > (0 : ℝ), ∀ᶠ j in atTop,
      unitMass ν m (w j).x (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ ≤ D * width (w j).x := by
  obtain ⟨A, hA, ha⟩ := unit_cap_price hν m
  obtain ⟨B, hB, hb⟩ := unit_belt_price hν hm hδ
  refine ⟨A + B, add_pos hA hB, ?_⟩
  filter_upwards [hx.eventually ha, hx.eventually hb] with j hj hk
  rw [add_mul]
  have hs := hw j
  exact (discard_integral hs hδ'.le (unitW_nonneg ν m (w j).x)
    (unitW_int ν m hs.hx)).trans (add_le_add (hj _ hs.ht) hk)

end Thermal.Stability.Rate.Leading
