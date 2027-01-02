/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateExtraIntegral

@[expose] public section

/-!
# A majorant on the wrong side

The dominant kernel there may be large. Keep its fractional power and
control the error term by a linear function of the actual error.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {a b : ℂ} {γ K d w : ℝ} {s e : Circle → ℝ} {z : Circle}

/-- Majorant for one tilted density on its wrong side. -/
def missMajorant (γ K d w : ℝ) (b : ℂ) (e : Circle → ℝ) (z : Circle) :=
  (K * d) ^ γ * (K ^ (1 - γ) * poissonP b z ^ (1 - γ) +
    (d + w) ^ (1 - γ) * remainder K (d + w) e z)

theorem missMajorant_nonneg (γ : ℝ) (hk : 0 ≤ K) (hd : 0 < d) (hw : 0 ≤ w)
    (hb : ‖b‖ < 1) (he : ∀ z, 0 ≤ e z) (z : Circle) :
    0 ≤ missMajorant γ K d w b e z := by
  have h₀ := he z
  have h₁ := poissonP_pos hb z
  unfold missMajorant remainder
  positivity

theorem tilted_miss_le (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hk : 0 ≤ K) (hd : 0 < d) (hw : 0 ≤ w)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (he : 0 ≤ e z) (hs : 0 ≤ s z)
    (h₁ : poissonP a z ≤ K * d) (h₂ : s z ≤ K * (poissonP b z + d) + e z) :
    tilted γ s a z ≤ missMajorant γ K d w b e z := by
  exact mul_le_mul (rpow_le_rpow (poissonP_pos ha z).le h₁ hγ)
    (split_tilt_power (sub_nonneg.mpr hg) (sub_le_self 1 hγ) hk hd.le (by positivity)
      (le_add_of_nonneg_right hw) he (poissonP_pos hb z).le hs h₂)
    (rpow_nonneg hs _) (by positivity)

end Thermal.Stability.Rate
