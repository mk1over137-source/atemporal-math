/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyControl

@[expose] public section

/-!
# Pass the corrected inequality to log Gamma
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open scoped Topology

theorem eulerCorrect_limit (c : ℝ) {γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    Tendsto (fun N => eulerCorrect N γ c x) atTop
      (𝓝 (splitAdjust γ x - c * x ^ 2 / 2)) := by
  have h := BohrMollerup.tendsto_log_gamma (show 0 < 1 + γ * x by positivity)
  have h₁ := BohrMollerup.tendsto_log_gamma (show 0 < 1 + x by positivity)
  simp only [eulerCorrect, splitAdjust, eulerLog, one_mul]
  exact ((h.sub h₁).add tendsto_const_nhds).sub tendsto_const_nhds

theorem splitAdjust_convex {γ R : ℝ} (hγ : 0 < γ) (hg : γ < 1) :
    ConvexOn ℝ (Set.Icc 0 R) (fun x => splitAdjust γ x - splitModulus γ R * x ^ 2 / 2) := by
  let c := splitModulus γ R
  refine ⟨convex_Icc 0 R, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := convex_Icc (𝕜 := ℝ) 0 R hx hy ha hb hab
  have h₀ := eulerCorrect_limit c hγ hxy.1
  have h₁ := eulerCorrect_limit c hγ hx.1
  have h₂ := eulerCorrect_limit c hγ hy.1
  exact le_of_tendsto_of_tendsto' h₀ ((h₁.const_mul a).add (h₂.const_mul b))
    (fun N => (eulerCorrect_convex N hγ hg).2 hx hy ha hb hab)
end Thermal.Stability.Rate
