/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrack
public import Thermal.LeadingBeltTransfer
public import Thermal.LeadingBeltLimit
public import Thermal.LeadingRemainder

@[expose] public section

/-!
# Comparing the profile, width and transferred single-belt weight
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {g c L C : ℝ}
  {γ : ℕ → ℝ} {w : ℕ → Window m}

/-- Above the transition, the comparison profile is bounded by a multiple
of the width along the selected sequence. -/
theorem Track.budget_above (a : Track ν γ w g c L C) (hg : 1 / 2 < g) :
    ∃ D > (0 : ℝ), ∀ᶠ j in atTop, budget γ w j ≤ D * width (w j).x := by
  have h := profile_div_width (m + 1) hg a.param a.depth
  have hb := belt_pos (Nat.succ_le_succ a.hm) hg a.hl
  refine ⟨_, add_pos hb one_pos, ?_⟩
  filter_upwards [h.eventually_lt_const (lt_add_one _)] with j hj
  exact (div_le_iff₀ (show 0 < width (w j).x from exp_pos _)).mp hj.le

variable [ν.IsHaarMeasure]

theorem above_transfer (a : Track ν γ w g c L C) (hg : 1 / 2 < g)
    {δ D : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hb : ∀ᶠ j in atTop, (∫ z in beltG δ, (w j).ρ z ∂ν) ≤ D * budget γ w j) :
    Tendsto (fun j =>
      ((∫ y in beltE m δ, balancedW ν m (γ j) (w j).x (w j).ρ y ∂configBase ν (m + 1)) -
        beltMass ν m (γ j) (w j).x δ (w j).ρ) / width (w j).x) atTop (𝓝 0) := by
  apply Belt.belt_transfer a.mass a.hm γ (fun j => (w j).x) g δ (fun j => (w j).ρ)
    hg a.hl hδ hδ' a.param a.depth
  · exact Eventually.of_forall fun j => by
      have d := profile_of_law (Nat.succ_pos m) (a.sel j).data
      exact ⟨d.meas, d.nn, d.mass⟩
  · have he : ∀ x, south (width x) = -poleAt x := fun _ => rfl
    simpa only [poolError, balancedPool, he, neg_neg] using a.base
  obtain ⟨B, -, h⟩ := a.budget_above hg
  obtain ⟨k, hk, hk'⟩ := (a.pos.and hb).exists
  have hD := nonneg_of_mul_nonneg_left ((integral_nonneg (a.sel k).data.h0).trans hk') hk
  refine ⟨D * B, ?_⟩
  filter_upwards [h, hb] with j hj hb'
  rw [mul_assoc]
  exact hb'.trans (mul_le_mul_of_nonneg_left hj hD)

theorem above_remainder (a : Track ν γ w g c L C) (hg : 1 / 2 < g)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ j in atTop,
      (∫ y in (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ,
        balancedW ν m (γ j) (w j).x (w j).ρ y ∂configBase ν (m + 1)) ≤
      (∫ y in beltE m δ, balancedW ν m (γ j) (w j).x (w j).ρ y
        ∂configBase ν (m + 1)) + η * width (w j).x := by
  obtain ⟨B, hB, h⟩ := a.budget_above hg
  refine remainder_upper a.mass a.hm (mul_pos a.hC hB) hg a.hl a.param a.depth a.sel ?_ η hη
  filter_upwards [a.small, h] with j hs hj
  rw [mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left hj a.hC.le)

theorem above_surplus (a : Track ν γ w g c L C) (hg : 1 / 2 < g)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ j in atTop, γ j * trialIncrease ν m (γ j) (w j).x δ ≤
      budget γ w j + 2 * η * width (w j).x := by
  have hu := Belt.belt_limit a.mass a.hm γ (fun j => (w j).x) g hg a.hl a.param a.depth η hη
  have hp := profile_div_width (m + 1) hg a.param a.depth
  filter_upwards [hu] with δ h
  filter_upwards [h, hp.eventually_const_lt (sub_lt_self _ hη)] with j hj hr
  have hd : 0 < width (w j).x := exp_pos _
  have hh : γ j * trialIncrease ν m (γ j) (w j).x δ / width (w j).x ≤
      belt (m + 1) g + η := by
    rw [trialIncrease, add_comm]
    exact sub_le_iff_le_add.mp (abs_le.mp hj).2
  unfold budget
  linarith only [(div_le_iff₀ hd).mp hh, (lt_div_iff₀ hd).mp hr]

end Thermal.Stability.Rate.Leading
