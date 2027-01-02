/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingOutside
public import Thermal.LeadingHoleLower

@[expose] public section

/-!
# The retained group law and its potential in the selected frame
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

variable (a : Track ν γ w g c L C) {δ : ℝ} {u : ℕ → Circle → ℝ}
include a

theorem Track.lost_zero (hd₀ : 0 < δ) (hd₁ : δ < 1 / 2) :
    Tendsto (fun j => lost ν (w j) δ) atTop (𝓝 0) := by
  obtain ⟨D, -, h⟩ := a.omitted hd₀ hd₁
  have h' := a.decay.const_mul D
  rw [mul_zero] at h'
  exact squeeze_zero' (Eventually.of_forall (a.lost_nn δ)) (h.mono fun _ hj => hj.2) h'

theorem Track.keep_data (hd₀ : 0 < δ) (hd₁ : δ < 1 / 2) :
    ∃ u : ℕ → Circle → ℝ, ∀ᶠ j in atTop, CircleData ν (keep ν (w j) δ) (u j) := by
  obtain ⟨N, h⟩ := eventually_atTop.mp ((a.lost_zero hd₀ hd₁).eventually_lt_const zero_lt_one)
  have he (j : ℕ) (hj : N ≤ j) := retained_data (Nat.succ_pos m) (a.sel j).data
    (outside_meas m δ) rfl (a.lost_nn δ j) (h j hj)
  choose! u hu using he
  exact ⟨u, eventually_atTop.mpr ⟨N, hu⟩⟩

omit [ν.IsHaarMeasure] in
theorem Track.keep_support (δ : ℝ) : ∀ᶠ j in atTop, ∀ᵐ y ∂configBase ν (m + 1),
    keep ν (w j) δ y ≠ 0 → y ∈ ⋃ i, narrowCap δ i := by
  refine Eventually.of_forall fun j => ?_
  have h := retained_support (a.sel j).data (outside_meas m δ) rfl
  rw [show (outside m δ)ᶜ = ⋃ i, narrowCap δ i from compl_compl _] at h
  exact h

theorem Track.keep_potential (hd₀ : 0 < δ) (hd₁ : δ < 1 / 2) (hd : ∀ᶠ j in atTop, CircleData ν (keep ν (w j) δ) (u j))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᵐ z ∂ν,
      |circlePotential ν (u j) z - circlePotential ν (balancedPool m (w j).x) z| ≤ ε := by
  have hr := a.retained_limit (a.lost_zero hd₀ hd₁) hd
  obtain ⟨H, hh, hi⟩ := Hole.retained_fit a.mass a.hm hd₀ hd₁ a.depth hd (a.keep_support δ) hr
  obtain ⟨r, ha, h⟩ := small_pair_potential a.mass a.hm he
  filter_upwards [hi, hh.eventually_lt_const ha] with j hj hj'
  have hb := poleAt_internal (a.sel j).hx
  exact h hb (by rw [norm_neg]; exact hb) hj hj'.le

end Thermal.Stability.Rate.Leading
