/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAmbiguity

@[expose] public section

/-!
# Integrating a label cost

The error per label involves only distinct pairs. The branch densities
have mass one, but their entropies need not be equal.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {Q : Fin n → X → ℝ} {δ : ℝ}

theorem mixture_integrable (h : ∀ i, Integrable (Q i) μ) :
    Integrable (mixture Q) μ :=
  (integrable_finsetSum _ (fun i _ => h i)).div_const _

theorem integral_mixture (h : ∀ i, Integrable (Q i) μ) :
    (∫ x, mixture Q x ∂μ) = (∑ i, ∫ x, Q i x ∂μ) / (n : ℝ) := by
  unfold mixture
  rw [integral_div, integral_finsetSum _ (fun i _ => h i)]

theorem mixture_mass (hn : 0 < n) (h : ∀ i, (∫ x, Q i x ∂μ) = 1) :
    (∫ x, mixture Q x ∂μ) = 1 := by
  rw [integral_mixture (fun i => Integrable.of_integral_ne_zero ((h i).trans_ne one_ne_zero))]
  simp [h, (show (n : ℝ) ≠ 0 by positivity)]

theorem label_integral (i : Fin n) (hone : (∫ x, Q i x ∂μ) = 1)
    (he : Integrable (fun x => Q i x * log (Q i x)) μ)
    (hi : ∀ k, i ≠ k → Integrable (fun x => √(Q i x * Q k x)) μ)
    (hs : ∀ k, i ≠ k → (∫ x, √(Q i x * Q k x) ∂μ) ≤ δ) :
    Integrable (labelCost Q i) μ ∧
      (∫ x, labelCost Q i x ∂μ) ≤ (∫ x, Q i x * log (Q i x) ∂μ) - log n +
        2 * ((n - 1 : ℕ) : ℝ) * δ := by
  let s := Finset.univ.erase i
  have hr (k) (hk : k ∈ s) := hi k (Finset.mem_erase.mp hk).1.symm
  have hu := (Integrable.of_integral_ne_zero (hone.trans_ne one_ne_zero)).mul_const (log n)
  have hv := (integrable_finsetSum s hr).const_mul 2
  have hc : Integrable (fun x => Q i x * log (Q i x) - Q i x * log n) μ := he.sub hu
  refine ⟨hc.add hv, ?_⟩
  unfold labelCost
  rw [integral_add hc hv, integral_sub he hu, integral_mul_const, hone, one_mul,
    integral_const_mul, integral_finsetSum s hr, mul_assoc]
  apply add_le_add le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    _ ≤ ∑ _k ∈ s, δ := Finset.sum_le_sum fun k hk => hs k (Finset.mem_erase.mp hk).1.symm
    _ = _ := by simp [s, Finset.card_erase_of_mem, nsmul_eq_mul]

end Thermal.Stability.Rate
