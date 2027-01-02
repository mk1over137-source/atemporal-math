/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCut

@[expose] public section

/-!
# Applying a comparison throughout a measurable side

A simultaneous pointwise bound on the assigned kernel and the reference
profile supplies both almost-everywhere premises of the tilted estimate.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {γ d w K A M v : ℝ}
  {a b : ℂ} {s σ e : Circle → ℝ} {S : Set Circle}

theorem restricted_comparison (hν : ν.real Set.univ = 2 * π) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hk : 0 ≤ K) (hd : 0 < d) (hw : 0 ≤ w) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hs : ∀ z, 0 ≤ s z) (hsm : Measurable s) (hsi : Integrable s ν)
    (he : ∀ z, 0 ≤ e z) (hei : Integrable e ν) (hew : (∫ z, e z ∂ν) ≤ w)
    (hdom : ∀ᵐ z ∂ν, s z ≤ A * σ z + e z)
    (hM : 0 ≤ M) (hv : d ≤ v) (hm : poleMass ν d γ b ≤ M * v)
    (hS : MeasurableSet S)
    (h : ∀ z ∈ S, poissonP a z ≤ K * d ∧ A * σ z ≤ K * (poissonP b z + d)) :
    (∫ z in S, tilted γ s a z ∂ν) ≤ wrongCost γ K M * (v + d ^ γ * w ^ (1 - γ)) := by
  refine wrong_side hν hγ hg hk hd hw ha hb hs hsm hsi he hei hew ?_ ?_ hM hv hm
  · filter_upwards [ae_restrict_mem hS] with z hz
    exact (h z hz).1
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hdom] with z hz hu
  exact hu.trans (add_le_add_left (h z hz).2 _)

end Thermal.Stability.Rate
