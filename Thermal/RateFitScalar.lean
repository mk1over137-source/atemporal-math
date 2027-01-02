/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitBound

@[expose] public section

/-!
# A secant estimate for the logarithm on a disk radius

Concavity bounds the log denominator by the chord between the
nearest and farthest point. The resulting affine term has no constant.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {r t : ℝ}

theorem log_secant (hr : 0 < r) (hr' : r < 1) (ht : |t| ≤ 1) :
    log (1 - r ^ 2) - log (1 + r ^ 2 - 2 * (r * t)) ≤
      (log (1 + r) - log (1 - r)) * t := by
  have h₁ := sub_pos.mpr hr'
  have h₂ : 0 < 1 + r := by positivity
  have h₃ : 0 ≤ (1 + t) / 2 := by linarith [(abs_le.mp ht).1]
  have h₄ : 0 ≤ (1 - t) / 2 := by linarith [(abs_le.mp ht).2]
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 - r)^2 ∈ Set.Ioi (0 : ℝ) from sq_pos_of_pos h₁)
    (show (1 + r)^2 ∈ Set.Ioi (0 : ℝ) from sq_pos_of_pos h₂)
    h₃ h₄ (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1 + t) / 2 * (1 - r)^2 + (1 - t) / 2 * (1 + r)^2 =
    1 + r^2 - 2 * (r * t) by ring, log_pow, log_pow, Nat.cast_ofNat] at h
  rw [show 1 - r^2 = (1 - r) * (1 + r) by ring, log_mul h₁.ne' h₂.ne']
  linarith only [h]

end Thermal.Stability.Rate
