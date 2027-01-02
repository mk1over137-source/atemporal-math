/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrackEntropy
public import Thermal.LeadingNarrowSupport

@[expose] public section

/-!
# The second conditioning preserves vanishing entropy
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

/-- Configurations discarded by the two-cap conditioning. -/
def outside (m : ℕ) (δ : ℝ) := (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ

theorem outside_meas (m : ℕ) (δ : ℝ) : MeasurableSet (outside m δ) :=
  (narrow_union_measurable _ _).compl

/-- The discarded probability in the selected frame. -/
def lost (ν : Measure Circle) (w : Window m) (δ : ℝ) :=
  ∫ y in outside m δ, w.P y ∂configBase ν (m + 1)

/-- Joint law retained by the second cut. -/
def keep (ν : Measure Circle) (w : Window m) (δ : ℝ) :=
  retained (lost ν w δ) (outside m δ) w.P

theorem Track.lost_nn (a : Track ν γ w g c L C) (δ : ℝ) (j : ℕ) :
    0 ≤ lost ν (w j) δ :=
  integral_nonneg (a.sel j).data.hp

theorem Track.retained_limit [ν.IsHaarMeasure] (a : Track ν γ w g c L C) {δ : ℝ} {u : ℕ → Circle → ℝ}
    (hp : Tendsto (fun j => lost ν (w j) δ) atTop (𝓝 0))
    (hd : ∀ᶠ j in atTop, CircleData ν (keep ν (w j) δ) (u j)) :
    Tendsto (fun j => relative ν (u j) (balancedPool m (w j).x)) atTop (𝓝 0) := by
  have h := (binEntropy_continuous.tendsto (0 : ℝ)).comp hp
  rw [binEntropy_zero] at h
  have h₁ := a.relative_limit.add (h.const_mul ((m + 1 : ℕ) : ℝ))
  have h₂ := h₁.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hp) (by norm_num)
  rw [mul_zero, zero_add, zero_div] at h₂
  refine squeeze_zero' (hd.mono fun j hj => nominal_nonneg a.mass (a.sel j).hx hj) ?_ h₂
  filter_upwards [hd, hp.eventually_lt_const zero_lt_one] with j hj hj'
  refine (le_div_iff₀ (sub_pos.mpr hj')).mpr ?_
  rw [mul_comm]
  have hx := (a.sel j).hx
  exact retained_entropy (Nat.succ_pos m) (a.sel j).data (outside_meas m δ)
    rfl (a.lost_nn δ j) hj' hj (balanced_profile ν m hx) (balancedPool_continuous m hx)
    (balancedPool_pos m hx) (balancedPool_mass a.mass m hx)

end Thermal.Stability.Rate.Leading
