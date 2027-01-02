/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateIntegral

@[expose] public section

/-!
# Integrating a product with one marked factor

Only the marked factor uses the restricted bound. Each remaining factor
contributes at most M regardless of its assigned side.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {n : ℕ} {ν : Measure Circle} [SigmaFinite ν] {I : Fin n → Set Circle}
  {f : Fin n → Circle → ℝ} {M L : ℝ}

theorem marked_integrable (hI : ∀ k, MeasurableSet (I k)) (hf : ∀ k, Integrable (f k) ν)
    (j : Fin n) : Integrable (fun x => ∏ k, marked I f j k (x k))
      (Measure.pi fun _ => ν) := by
  apply Integrable.fintype_prod
  intro k
  unfold marked
  split
  · exact (hf k).indicator (hI k)
  · exact hf k

theorem marked_bound (hI : ∀ k, MeasurableSet (I k)) (hf : ∀ k z, 0 ≤ f k z)
    (hm : ∀ k, (∫ z, f k z ∂ν) ≤ M) (hl : ∀ k, (∫ z in I k, f k z ∂ν) ≤ L)
    (j : Fin n) :
    (∫ x, ∏ k, marked I f j k (x k) ∂Measure.pi fun _ => ν) ≤ L * M ^ (n - 1) := by
  let v k := ∫ z, marked I f j k z ∂ν
  have h0 (k) : 0 ≤ v k := integral_nonneg (marked_nonneg I hf j k)
  have hj : v j ≤ L := by
    simpa only [v, marked, ite_true, integral_indicator (hI j)] using hl j
  have ht : (∏ k ∈ Finset.univ.erase j, v k) ≤ ∏ _k ∈ Finset.univ.erase j, M := by
    apply Finset.prod_le_prod₀ (fun k _ => h0 k)
    intro k hk
    simpa only [v, marked, ite_eq_right (Finset.ne_of_mem_erase hk)] using hm k
  rw [integral_fintype_prod_eq_prod (marked I f j)]
  change (∏ k, v k) ≤ _
  rw [← Finset.mul_prod_erase _ v (Finset.mem_univ j)]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin] at ht
  exact mul_le_mul hj ht (Finset.prod_nonneg fun k _ => h0 k) ((h0 j).trans hj)

end Thermal.Stability.Rate
