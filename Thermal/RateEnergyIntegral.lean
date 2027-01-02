/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyMap

@[expose] public section

/-!
# A uniform bound for the trimmed pairing
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ}
  {n : ℕ} {P : (Fin n → Circle) → ℝ} {c r R γ : ℝ}

theorem trimmed_cap (ν : Measure Circle) [ν.IsHaarMeasure] (n : ℕ)
    (hc : 0 < c) (hr : 0 < r) :
    ∃ T : ℝ, ∀ u : Circle → ℝ, Integrable u ν → (∀ z, 0 ≤ u z) → (∫ z, u z ∂ν) = n →
      |∫ x, ∫ y, (u x - c) * (u y - c) * trimmed r (x, y) ∂ν ∂ν| ≤ T := by
  have hk := continuous_trimmed hr
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  refine ⟨((n : ℝ) + ν.real Set.univ * c) ^ 2 * A, ?_⟩
  intro u hi h₀ hm
  have ha : Integrable (fun x => u x + c) ν := hi.add (integrable_const (μ := ν) c)
  have hb : Integrable (fun x => u x - c) ν := hi.sub (integrable_const (μ := ν) c)
  have ht := (hb.mul_prod hb).mul_bdd hk.aestronglyMeasurable
    (ae_of_all _ fun z => hA z (Set.mem_univ _))
  have h (x : Circle) : ‖u x - c‖ ≤ u x + c := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [h₀ x, hc]
  rw [← integral_prod _ ht, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((ha.mul_prod ha).mul_const A) ?_).trans_eq
  · rw [integral_mul_const, integral_prod_mul (fun x => u x + c) (fun y => u y + c),
      integral_add hi (integrable_const _), hm,
      integral_const, smul_eq_mul, sq]
  · exact ae_of_all _ fun z => by
      simp only [norm_mul]
      exact mul_le_mul (mul_le_mul (h _) (h _) (norm_nonneg _)
        (add_nonneg (h₀ _) hc.le)) (hA z (Set.mem_univ _)) (norm_nonneg _)
        (mul_nonneg (add_nonneg (h₀ _) hc.le) (add_nonneg (h₀ _) hc.le))
end Thermal.Stability.Rate
