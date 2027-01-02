/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedModel

@[expose] public section

/-!
# Cost of a cut mass discrepancy in one mode
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem real_moment_gap {a b N x y L : ℝ}
    (ha : |L * x - (2 * a - N)| < 1 / 64) (hb : |L * y - (2 * b - N)| < 1 / 64)
    (hd : 1 / 32 ≤ |a - b|) : 1 / 32 ≤ |L * (x - y)| := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp ha
  obtain ⟨h₃, h₄⟩ := abs_lt.mp hb
  rcases le_abs.mp hd with h | h
  · exact le_abs.mpr (.inl (by linarith only [h, h₁, h₄]))
  · exact le_abs.mpr (.inr (by linarith only [h, h₂, h₃]))

theorem single_mode_cost {ν : Measure Circle} {v ρ : Circle → ℝ} {k : ℕ} {a b N : ℝ}
    (ha : |((k : ℝ) + 1) * (circleModes ν v k).re - (2 * a - N)| < 1 / 64)
    (hb : |((k : ℝ) + 1) * (circleModes ν ρ k).re - (2 * b - N)| < 1 / 64)
    (hd : 1 / 32 ≤ |a - b|) :
    1 / ((k : ℝ) + 1) ≤ 1024 * modeGap ν v ρ k := by
  have hp : 0 < (k : ℝ) + 1 := by positivity
  have h := real_moment_gap ha hb hd
  rw [abs_mul, abs_of_pos hp, ← Complex.sub_re] at h
  have he := h.trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hp.le)
  rw [div_le_iff₀ hp, modeGap]
  linarith only [pow_le_pow_left₀ (by norm_num) he 2]
end Thermal.Stability.Rate
