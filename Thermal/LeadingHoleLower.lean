/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingHolePrices

@[expose] public section

/-!
# Sharp hole price for the law retained in the two caps
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Hole

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {δ : ℝ} {x : ℕ → ℝ} {Q : ℕ → (Fin (m + 1) → Circle) → ℝ} {u : ℕ → Circle → ℝ}

theorem retained_lower {γ : ℕ → ℝ} {g : ℝ}
    (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : Tendsto x atTop atTop)
    (hd : ∀ᶠ j in atTop, CircleData ν (Q j) (u j))
    (hs : ∀ᶠ j in atTop, ∀ᵐ y ∂configBase ν (m + 1), Q j y ≠ 0 → y ∈ ⋃ i, narrowCap δ i)
    (hr : Tendsto (fun j => relative ν (u j) (balancedPool m (x j))) atTop (𝓝 0))
    (hg : 0 < g) (hg' : g < 1) (hγ : Tendsto γ atTop (𝓝 g)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, threshold (m + 1) (γ j) +
      γ j * (∫ z in beltG δ, balancedPool m (x j) z ∂ν) ≤
        deficit ν (γ j) (Q j) (u j) + 2 * γ j *
          restrictedCost (law ν (u j)) (Metric.ball (1 : Circle) δ) + ε * width (x j) := by
  have hp := (hγ.eventually_const_lt hg).mono fun _ h => h.le
  obtain ⟨f, k, hsplit⟩ := select_groups hm hδ' hp hd hs
  obtain ⟨hr₁, hr₂⟩ := group_limits hν hm hδ hδ' hx hd hs hr
  have h₁ := left_price hν hδ hx hg hg' hγ (hsplit.mono fun _ h => h.1) hr₁ (half_pos hε)
  have h₂ := right_price hν hm hδ hx hg hg' hγ (hsplit.mono fun _ h => h.2.1)
    ((hd.and hs).mono fun _ h => right_support h.1 h.2) hr₂ (half_pos hε)
  filter_upwards [hx.eventually (eventually_ge_atTop 0), hp, hsplit, h₁, h₂]
    with j hx' hj hd' ha hb
  have hu := mul_le_mul_of_nonneg_left (belt_le ν hm hx' δ) hj
  change threshold _ _ + _ ≤ _ + 2 * γ j * restrictedCost (law ν (u j)) (northCap δ) + _
  linarith only [hu, hd'.2.2, ha, hb]

end Thermal.Stability.Rate.Leading.Hole
