/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameBound

@[expose] public section

/-!
# Both wrong sides of the same cut

Outside the ball the positive pole is small. Inside, the negative pole
is small. In each case the other reference controls the profile.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {a b : ℂ} {d t A : ℝ}

theorem outside_comparison (m : ℕ) (hA : 0 ≤ A) (hd : 0 < d) (hl : d ≤ 1 / 2)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h₁ : ‖pole (-south d) a‖ ≤ 1 / 2)
    (h₂ : ‖pole (south d) b‖ ≤ 1 / 2) (ht : 3 / 4 ≤ t)
    {z : Circle} (hz : z ∉ Metric.ball (1 : Circle) t) :
    poissonP a z ≤ comparisonCost m A * d ∧
      A * pool m a b z ≤ comparisonCost m A * (poissonP (south d) z + d) := by
  have hu := south_interior hd (by linarith)
  have hv : ‖-south d‖ < 1 := by rwa [norm_neg]
  have hp := poissonP_pos hu z
  have hs := near_off hv ha h₁ (north_off hd hl ht hz)
  have hg := poisson_near_le hu hb h₂ z
  exact ⟨hs.trans (mul_le_mul_of_nonneg_right (le_comparisonCost m hA) hd.le),
    pool_off m hA hd.le hp.le (by linarith) (by linarith)⟩

theorem inside_comparison (m : ℕ) (hA : 0 ≤ A) (hd : 0 < d) (hl : d ≤ 1 / 2)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h₁ : ‖pole (-south d) a‖ ≤ 1 / 2)
    (h₂ : ‖pole (south d) b‖ ≤ 1 / 2) (ht : t ≤ 5 / 4)
    {z : Circle} (hz : z ∈ Metric.ball (1 : Circle) t) :
    poissonP b z ≤ comparisonCost m A * d ∧
      A * pool m a b z ≤ comparisonCost m A * (poissonP (-south d) z + d) := by
  have hu := south_interior hd (by linarith)
  have hv : ‖-south d‖ < 1 := by rwa [norm_neg]
  have hp := poissonP_pos hv z
  have hs := near_off hu hb h₂ (south_off hd hl ht hz)
  have hg := poisson_near_le hv ha h₁ z
  exact ⟨hs.trans (mul_le_mul_of_nonneg_right (le_comparisonCost m hA) hd.le),
    pool_off m hA hd.le hp.le (by linarith) (by linarith)⟩

end Thermal.Stability.Rate
