/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateLabelCost

@[expose] public section

/-!
# The entropy estimate for a uniform mixture

Use one common upper bound on the off-diagonal affinities. There is no
pointwise separation or strict positivity hypothesis on the densities.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {Q : Fin n → X → ℝ} {δ c : ℝ}

/-- Integral of the signed entropy integrand with respect to the base. -/
def ent (μ : Measure X) (f : X → ℝ) := ∫ x, f x * log (f x) ∂μ

theorem avg_shift_bound (hn : 0 < n) {u v : Fin n → ℝ} (h : ∀ i, u i ≤ v i + c) :
    (∑ i, u i) / (n : ℝ) ≤ (∑ i, v i) / (n : ℝ) + c := by
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i))
    (Nat.cast_nonneg n)).trans_eq ?_
  rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

theorem mixture_ent_bound (hn : 0 < n) (hp : ∀ i x, 0 ≤ Q i x)
    (hone : ∀ i, (∫ x, Q i x ∂μ) = 1)
    (he : ∀ i, Integrable (fun x => Q i x * log (Q i x)) μ)
    (hm : Integrable (fun x => mixture Q x * log (mixture Q x)) μ)
    (hi : ∀ i k, i ≠ k → Integrable (fun x => √(Q i x * Q k x)) μ)
    (hs : ∀ i k, i ≠ k → (∫ x, √(Q i x * Q k x) ∂μ) ≤ δ) :
    ent μ (mixture Q) ≤ (∑ i, ent μ (Q i)) / (n : ℝ) - log n +
      2 * ((n - 1 : ℕ) : ℝ) * δ := by
  have ha (i) := label_integral i (hone i) (he i) (hi i) (hs i)
  have hb (i) := (ha i).1
  refine (integral_mono hm (mixture_integrable hb) (mixture_log_bound hn hp)).trans ?_
  rw [integral_mixture hb, sub_eq_add_neg, add_assoc]
  refine avg_shift_bound hn fun i => ?_
  simpa only [ent, sub_eq_add_neg, add_assoc] using (ha i).2

end Thermal.Stability.Rate
