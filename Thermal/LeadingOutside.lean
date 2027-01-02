/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDiscard
public import Thermal.LeadingRetainLimit
public import Thermal.LeadingBelowPrice
public import Thermal.LeadingAbove

@[expose] public section

/-!
# Estimating the excluded weight at all limiting temperatures
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

/-- Total tilted weight outside the two-cap event. -/
def excluded (ν : Measure Circle) (w : Window m) (γ δ : ℝ) :=
  ∫ y in outside m δ, balancedW ν m γ w.x w.ρ y ∂configBase ν (m + 1)

theorem Track.omitted (a : Track ν γ w g c L C) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1 / 2) :
    ∃ D > (0 : ℝ), ∀ᶠ j in atTop,
      (∫ z in beltG δ, (w j).ρ z ∂ν) ≤ D * budget γ w j ∧ lost ν (w j) δ ≤ D * budget γ w j :=
  discard_budget a.mass a.hm a.hg a.hl a.param a.depth a.sel a.hC a.small hd hd'

theorem Track.excluded_le (a : Track ν γ w g c L C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      excluded ν (w j) (γ j) δ ≤ (1 + ε) * budget γ w j +
        γ j * (∫ z in beltG δ, balancedPool m (w j).x z ∂ν) +
        (1 - γ j) * (∫ z in beltG δ, (w j).ρ z ∂ν) := by
  have hb (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1 / 2) :
      ∃ D > (0 : ℝ), ∀ᶠ j in atTop, (∫ z in beltG δ, (w j).ρ z ∂ν) ≤ D * budget γ w j := by
    obtain ⟨D, hD, h⟩ := a.omitted hd hd'
    exact ⟨D, hD, h.mono fun _ hj => hj.1⟩
  rcases le_or_gt g (1 / 2) with hg | hg
  · have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT one_half_pos
    filter_upwards [hδ] with δ hd
    have h := below_price a hg (hb δ hd.1 hd.2) (unit_belt_price a.mass a.hm hd.1)
      (fun j => discard_cover (a.sel j) hd.2.le) he
    filter_upwards [h, a.param.eventually (Icc_mem_nhds a.hg a.hl)] with j hj hγ
    have hs := balanced_profile ν m (a.sel j).hx
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hj
      (mul_nonneg hγ.1 (integral_nonneg hs.nn)))
      (mul_nonneg (sub_nonneg.mpr hγ.2) (integral_nonneg (a.sel j).data.h0))
  exact above_price a hg hb he

end Thermal.Stability.Rate.Leading
