/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitLaw

@[expose] public section

/-!
# Cross entropy against the independent product

The proofs accept any two density representatives of the block
marginals. All support identities are almost everywhere statements.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {q : X × Y → ℝ}

variable {f : X → ℝ} {g : Y → ℝ}

theorem BlockLaw.product_support (d : BlockLaw (μ.prod ν) q)
    (hf : Measurable f) (hg : Measurable g)
    (h₁ : (law (μ.prod ν) q).map Prod.fst = law μ f)
    (h₂ : (law (μ.prod ν) q).map Prod.snd = law ν g) :
    ∀ᵐ z ∂μ.prod ν, 0 < q z → 0 < f z.1 * g z.2 := by
  filter_upwards [positive_on_image d.meas hf measurable_fst h₁,
    positive_on_image d.meas hg measurable_snd h₂] with z hz hz'
  exact fun h => mul_pos (hz h) (hz' h)

theorem BlockLaw.product_cross (d : BlockLaw (μ.prod ν) q)
    (df : BlockLaw μ f) (dg : BlockLaw ν g)
    (h₁ : (law (μ.prod ν) q).map Prod.fst = law μ f)
    (h₂ : (law (μ.prod ν) q).map Prod.snd = law ν g) :
    Integrable (fun z => q z * log (f z.1 * g z.2)) (μ.prod ν) ∧
      (∫ z, q z * log (f z.1 * g z.2) ∂μ.prod ν) =
        (∫ x, f x * log (f x) ∂μ) + ∫ y, g y * log (g y) ∂ν := by
  obtain ⟨hi, he⟩ := log_of_image d.meas d.nn df measurable_fst h₁
  obtain ⟨hj, he'⟩ := log_of_image d.meas d.nn dg measurable_snd h₂
  have hw : (fun z => q z * log (f z.1 * g z.2)) =ᵐ[μ.prod ν]
      fun z => q z * log (f z.1) + q z * log (g z.2) := by
    filter_upwards [positive_on_image d.meas df.meas measurable_fst h₁,
      positive_on_image d.meas dg.meas measurable_snd h₂] with z hz hz'
    rcases (d.nn z).eq_or_lt with h | h
    · simp [← h]
    rw [log_mul (hz h).ne' (hz' h).ne', mul_add]
  exact ⟨(hi.add hj).congr hw.symm, (integral_congr_ae hw).trans
    ((integral_add hi hj).trans (congrArg₂ (· + ·) he he'))⟩
end Thermal.Stability.Rate
