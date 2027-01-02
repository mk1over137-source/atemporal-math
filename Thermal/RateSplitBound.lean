/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitIdentity

@[expose] public section

/-!
# The entropy loss is the cost of dependence

Once probability laws with finite entropy are given for both
marginals, the comparison only needs s-finite bases.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {q : X × Y → ℝ}

theorem BlockLaw.dependence [SFinite μ] [SFinite ν] (d : BlockLaw (μ.prod ν) q)
    {f : X → ℝ} {g : Y → ℝ} (df : BlockLaw μ f) (dg : BlockLaw ν g)
    (h₁ : (law (μ.prod ν) q).map Prod.fst = law μ f)
    (h₂ : (law (μ.prod ν) q).map Prod.snd = law ν g) :
    let H := (∫ z, q z * log (q z) ∂μ.prod ν) -
      ((∫ x, f x * log (f x) ∂μ) + ∫ y, g y * log (g y) ∂ν)
    0 ≤ H ∧ (H = 0 ↔ q =ᵐ[μ.prod ν] fun z => f z.1 * g z.2) := by
  have hp : (∫ z, f z.1 * g z.2 ∂μ.prod ν) = 1 := by
    rw [integral_prod_mul, df.one, dg.one, one_mul]
  obtain ⟨hi, he⟩ := d.product_cross df dg h₁ h₂
  have hf := gibbs d.integrable (df.integrable.mul_prod dg.integrable)
    (ae_of_all _ d.nn) (ae_of_all _ fun z => mul_nonneg (df.nn z.1) (dg.nn z.2))
    d.one (d.product_support df.meas dg.meas h₁ h₂) d.ent hi
  simpa only [hp, he, log_one, add_zero, div_one] using hf

theorem BlockLaw.block_entropy [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (d : BlockLaw (μ.prod ν) q) :
    let f := firstBlock ν q
    let g := secondBlock μ q
    let H := (∫ z, q z * log (q z) ∂μ.prod ν) -
      ((∫ x, f x * log (f x) ∂μ) + ∫ y, g y * log (g y) ∂ν)
    0 ≤ H ∧ (H = 0 ↔ q =ᵐ[μ.prod ν] fun z => f z.1 * g z.2) :=
  d.dependence d.first d.second d.map_first d.map_second
end Thermal.Stability.Rate
