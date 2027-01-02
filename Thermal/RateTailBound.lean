/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCostBounds

@[expose] public section

/-!
# The restricted tilted estimate with an integrable error

The two profile comparisons need to hold only almost everywhere on the
chosen side. The total error is measured on the whole circle.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {γ K d w M v : ℝ} {a b : ℂ}
  {s e : Circle → ℝ} {S : Set Circle}

theorem wrong_side (hν : ν.real Set.univ = 2 * π) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hk : 0 ≤ K) (hd : 0 < d) (hw : 0 ≤ w) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hs : ∀ z, 0 ≤ s z) (hsm : Measurable s) (hsi : Integrable s ν)
    (he : ∀ z, 0 ≤ e z) (hei : Integrable e ν) (hew : (∫ z, e z ∂ν) ≤ w)
    (h₁ : ∀ᵐ z ∂ν.restrict S, poissonP a z ≤ K * d)
    (h₂ : ∀ᵐ z ∂ν.restrict S, s z ≤ K * (poissonP b z + d) + e z)
    (hM : 0 ≤ M) (hv : d ≤ v) (hm : poleMass ν d γ b ≤ M * v) :
    (∫ z in S, tilted γ s a z ∂ν) ≤ wrongCost γ K M * (v + d ^ γ * w ^ (1 - γ)) := by
  have hi := missMajorant_int γ K d w hb hei
  have hn := ae_of_all ν (missMajorant_nonneg γ hk hd hw hb he)
  refine le_trans ?_ ((setIntegral_le_integral (s := S) hi hn).trans
    (missMajorant_cost hν hγ hg hk hd hw hb hei hew hM hv hm))
  refine integral_mono_ae (tilted_integrable hγ hg hsm hs hsi ha).integrableOn
    hi.integrableOn ?_
  filter_upwards [h₁, h₂] with z hz hy
  exact tilted_miss_le hγ hg hk hd hw ha hb (he z) (hs z) hz hy

end Thermal.Stability.Rate
