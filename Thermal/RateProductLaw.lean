/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateIntegrate

@[expose] public section

/-!
# A union bound under a product density

An event forcing at least one restricted coordinate has mass bounded by
one restricted integral times the remaining total masses and the number
of possible witnesses.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {n : ℕ} {ν : Measure Circle} [SigmaFinite ν] {I : Fin n → Set Circle}
  {E : Set (Fin n → Circle)} {f : Fin n → Circle → ℝ} {M L : ℝ}

theorem miss_integral (hE : MeasurableSet E)
    (hw : ∀ x ∈ E, ∃ j, x j ∈ I j) (hI : ∀ k, MeasurableSet (I k))
    (hf : ∀ k z, 0 ≤ f k z) (hi : ∀ k, Integrable (f k) ν)
    (hm : ∀ k, (∫ z, f k z ∂ν) ≤ M) (hl : ∀ k, (∫ z in I k, f k z ∂ν) ≤ L) :
    (∫ x in E, ∏ k, f k (x k) ∂Measure.pi fun _ => ν) ≤ n * (L * M ^ (n - 1)) := by
  let μ := Measure.pi fun _ : Fin n => ν
  let v (j : Fin n) (x : Fin n → Circle) := ∏ k, marked I f j k (x k)
  have hv (j) : Integrable (v j) μ := marked_integrable hI hi j
  have hs := integrable_finsetSum Finset.univ (fun j _ => hv j)
  calc
    _ ≤ ∫ x in E, ∑ j, v j x ∂μ :=
      setIntegral_mono_on (Integrable.fintype_prod hi).integrableOn hs.integrableOn hE
        fun x hx => product_union hf (hw x hx)
    _ ≤ ∫ x, ∑ j, v j x ∂μ :=
      setIntegral_le_integral hs (ae_of_all _ fun x =>
        Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun k _ => marked_nonneg I hf j k (x k))
    _ = ∑ j, ∫ x, v j x ∂μ := integral_finsetSum _ fun j _ => hv j
    _ ≤ ∑ _j : Fin n, L * M ^ (n - 1) :=
      Finset.sum_le_sum fun j _ => marked_bound hI hf hm hl j
    _ = _ := by simp [nsmul_eq_mul]

end Thermal.Stability.Rate
