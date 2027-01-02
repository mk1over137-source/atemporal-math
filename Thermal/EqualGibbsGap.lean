/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualGibbsDual

@[expose] public section

/-!
# From rough boundary saturation to vanishing along the entire Poisson flow
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal

variable {n : ℕ} {γ : ℝ}

namespace Poisson

/-- Vanishing derivative of the explicit tilted log partition gap. -/
def ZeroRate (ν : Measure Circle) (n : ℕ) (γ : ℝ) (t : ℕ → ℂ) : Prop :=
  ∀ s, 0 < s → logPartitionRate (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)) γ
    (V t) (V' t) (p n t) (p' n t) s + 2 * γ * ∑' k, ‖radialMode t s k‖ ^ 2 = 0

/-- Saturation of the smooth partition estimate at every positive time. -/
def ZeroGap (ν : Measure Circle) (n : ℕ) (γ : ℝ) (t : ℕ → ℂ) : Prop :=
  ∀ s, 0 < s →
    log (partition (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)) γ (V t) (p n t) s) -
      γ * fourierCost t s = 0

/-- For differentiable Poisson data the vanishing conditions are equivalent.
A constant gap must be zero by convergence to equilibrium. -/
theorem zeroGap_iff_zeroRate (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) {t : ℕ → ℂ}
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hp : ∀ s, 0 < s → ∀ z, 0 < p n t s z) :
    ZeroGap ν n γ t ↔ ZeroRate ν n γ t := by
  let a := evolution ν hν hγ hγ' ht hp
  change (∀ s, 0 < s → a.gap s = 0) ↔ ∀ s, 0 < s → a.rate s = 0
  constructor
  · intro h s hs
    apply (a.derivative s hs).unique
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hs] with u hu using h u hu
  · intro h s hs
    have hd : DifferentiableOn ℝ a.gap (Ioi 0) :=
      fun u hu => (a.derivative u hu).differentiableAt.differentiableWithinAt
    have he : EqOn (deriv a.gap) 0 (Ioi 0) := fun u hu =>
      (a.derivative u hu).deriv.trans (h u hu)
    apply tendsto_nhds_unique _ a.limit
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hd he hs hu

private theorem sampled {t : ℕ → ℂ} (a : Evolution n γ Circle t)
    (hrate : ∀ s, 0 < s → 0 ≤ a.rate s)
    (τ : ℝ → ℝ) (hτ : Tendsto τ (𝓝[>] 0) (𝓝[>] 0))
    {c : ℝ} (hz : Tendsto (a.gap ∘ τ) (𝓝[>] 0) (𝓝 c)) :
    c = 0 ↔ ∀ s, 0 < s → a.gap s = 0 := by
  constructor
  · intro h s hs
    have hmo : MonotoneOn a.gap (Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx => (a.derivative x hx).continuousAt.continuousWithinAt) ?_ ?_
      · rw [isOpen_Ioi.interior_eq]
        exact fun x hx => (a.derivative x hx).differentiableAt.differentiableWithinAt
      · rw [isOpen_Ioi.interior_eq]
        exact fun x hx => (a.derivative x hx).deriv.symm ▸ hrate x hx
    apply le_antisymm
    · apply ge_of_tendsto a.limit
      filter_upwards [eventually_ge_atTop s] with u hu using hmo hs (hs.trans_le hu) hu
    · rw [← h]
      apply le_of_tendsto hz
      have hs' := tendsto_nhdsWithin_iff.mp hτ
      filter_upwards [hs'.2, hs'.1.eventually (gt_mem_nhds hs)] with u hu hv
      exact hmo hu hs (le_of_lt hv)
  · intro h
    refine tendsto_nhds_unique hz (tendsto_const_nhds.congr' ?_)
    filter_upwards [(tendsto_nhdsWithin_iff.mp hτ).2] with u hu using (h (τ u) hu).symm

/-- A saturated rough dual mass is equivalent to saturation on the entire
smooth path. A sampled limit at the rough end suffices in both directions. -/
theorem dual_iff_gap (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hn : 0 < n) {ρ : Circle → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (hmass : ∫ x, ρ x ∂ν = n)
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν)
    (hm : (∫ x, gibbsWeight γ chordProduct ρ (circlePotential ν ρ) x
      ∂Measure.pi (fun _ : Fin n => ν)) ≠ 0) :
    log (∫ x, gibbsWeight γ chordProduct ρ (circlePotential ν ρ) x
      ∂Measure.pi (fun _ : Fin n => ν)) =
      angleCost n γ + γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) ↔
      ZeroGap ν n γ (circleModes ν ρ) := by
  have hi := Integrable.of_integral_ne_zero (hmass.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have ht := finite hi h0 hS
  have hp : ∀ s, 0 < s → ∀ x, 0 < p n (circleModes ν ρ) s x :=
    fun _ => p_positive ν h0 hn hmass
  let a := evolution ν hν hγ.le hγ' ht hp
  have hs : ∀ s, 0 < s → 0 ≤ a.rate s :=
    fun s hs => poisson_sign ν hγ hγ' hn _ ht s hs (hp s hs)
  have hb : Nonempty (Along a) := boundary ν hν hγ.le hγ' hρ h0 hS hn hmass
  obtain ⟨b⟩ := hb
  obtain ⟨A, hA, -⟩ := V_bounded hi h0 hS
  have hl : ∀ s, 0 < s → ∀ x, -A ≤ a.V s x := fun s _ x => (abs_le.mp (hA s x)).1
  have hx : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes ν ρ) s k * (x : ℂ) ^ (k + 1)).re :=
    fun _ hs _ => ite_eq_left hs
  have hz := (log_boundary b.data chordProduct_nonneg
    (fun s hu => hp _ (b.pos s hu)) hm).sub
    (((tendsto_fourierCost_zero a.finite).comp b.limit).const_mul γ)
  rw [b.energy hl hx, add_comm, ← sub_eq_iff_eq_add, ← sub_eq_zero]
  exact sampled a hs b.τ b.limit hz

end Poisson

end Thermal
