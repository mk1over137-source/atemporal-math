/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationLimit

@[expose] public section

/-!
# A lower bound using the shifted independent cost

After adding log 2 to both kernels the correlated term is nonnegative.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {ν : Measure Circle} {I : Set Circle}
  {Q : (Fin n → Circle) → ℝ} {u : Circle → ℝ}

theorem shifted_bound [ν.IsHaarMeasure] (h : n = k + l) (hk : 0 < k) (hl : 0 < l)
    (hI : MeasurableSet I) {γ : ℝ} (hγ : 0 ≤ γ) (d : CircleData ν Q u)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    ∃ (f : (Fin k → Circle) → ℝ) (g : (Fin l → Circle) → ℝ),
      CircleData ν f (I.indicator u) ∧ CircleData ν g (Iᶜ.indicator u) ∧
      splitCost n k l γ + deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u) -
        2 * γ * restrictedCost (law ν u) I ≤ deficit ν γ Q u := by
  obtain ⟨f, g, a, df, dg, hi, -, he⟩ := fixed_count h hk hl hI γ d hs
  let _ : IsProbabilityMeasure (sortedLaw ν h I Q) := a.data.prob
  have hf := integral_mono (integrable_const _) hi rawCross_floor
  rw [integral_const, probReal_univ, one_smul] at hf
  have hc := (crossLog_mean (profile_of_law hk df) (profile_of_law hl dg)).2
  rw [df.mass_eq, dg.mass_eq] at hc
  rw [(independent_mean hk hl df dg).2] at he
  refine ⟨f, g, df, dg, le_trans ?_ he⟩
  rw [restrictedCost, ← law_restrict _ _ hI, ← law_restrict _ _ hI.compl, hc,
    sub_eq_add_neg, ← mul_neg]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [hf]
end Thermal.Stability.Rate
