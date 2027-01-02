/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMixtureIntensity

@[expose] public section

/-!
# Entropy and deficit after averaging

The common unlabelled intensity makes its logarithmic energy and
entropy terms cancel exactly from the comparison.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {r n m : ℕ} {ν : Measure Circle} {ρ : Circle → ℝ}
  {Q : Fin r → (Fin n → Circle) → ℝ} {γ ε A : ℝ}

theorem mixture_deficit (hr : 0 < r) (d : ∀ i, CircleData ν (Q i) ρ)
    (he : let μ := Measure.pi (fun _ : Fin n => ν)
          ent μ (mixture Q) ≤ (∑ i, ent μ (Q i)) / (r : ℝ) - log r + ε) :
    deficit ν γ (mixture Q) ρ ≤ (∑ i, deficit ν γ (Q i) ρ) / (r : ℝ) - log r + ε := by
  dsimp only [deficit]
  rw [(mixture_linear (fun i => (d i).hH)).2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ (by positivity), add_div, mul_div_assoc]
  dsimp only [ent] at he
  linarith only [he]

theorem mixture_deficit_le (hr : 0 < r) (d : ∀ i, CircleData ν (Q i) ρ)
    (he : let μ := Measure.pi (fun _ : Fin n => ν)
          ent μ (mixture Q) ≤ (∑ i, ent μ (Q i)) / (r : ℝ) - log r + ε)
    (ha : ∀ i, deficit ν γ (Q i) ρ ≤ A) :
    deficit ν γ (mixture Q) ρ ≤ A - log r + ε := by
  refine (mixture_deficit hr d he).trans (add_le_add (sub_le_sub ?_ le_rfl) le_rfl)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => ha i))
    (Nat.cast_nonneg r)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity)]

end Thermal.Stability.Rate
