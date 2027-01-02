/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateProfileEntropy

@[expose] public section

/-!
# Absorbing the fixed mass into the exceptional constant

Apply the preceding calculation with allowed error N(H+p).
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {C N γ x H p : ℝ}

theorem enlarge_mass (hC : 0 ≤ C) (hN : 0 ≤ N) (hx : 0 ≤ x)
    (hH : 0 ≤ H) (hp : 0 ≤ p) :
    C * (scale γ x + width x ^ γ * (N * (H + p)) ^ (1 - γ)) ≤
      C * (1 + N ^ (1 - γ)) * (scale γ x + width x ^ γ * (H + p) ^ (1 - γ)) := by
  rw [mul_rpow hN (add_nonneg hH hp), mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  have hw : 0 < width x := exp_pos _
  have h₁ := mul_nonneg (rpow_nonneg hN (1 - γ)) (scale_positive γ hx).le
  have h₂ := mul_nonneg (rpow_nonneg hw.le γ) (rpow_nonneg (add_nonneg hH hp) (1 - γ))
  linarith only [h₁, h₂]

end Thermal.Stability.Rate
