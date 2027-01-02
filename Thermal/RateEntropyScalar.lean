/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyLimit

@[expose] public section

/-!
# Two chords with interchanged weights
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem increment_pair {f : ℝ → ℝ} {x r s R : ℝ} (hf : ConvexOn ℝ (Set.Icc 0 R) f)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hs : 0 ≤ s) (hR : x + r + s ≤ R) :
    f (x + r) + f (x + s) ≤ f x + f (x + r + s) := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  have hd := add_pos_of_pos_of_nonneg h hs
  have h₀ : x ∈ Set.Icc 0 R := ⟨hx, by linarith⟩
  have h₁ : x + r + s ∈ Set.Icc 0 R := ⟨by positivity, hR⟩
  have ha := div_nonneg hr hd.le
  have hb := div_nonneg hs hd.le
  have hab : r / (r + s) + s / (r + s) = 1 := by rw [← add_div, div_self hd.ne']
  have h₂ := hf.2 h₀ h₁ hb ha (by rw [add_comm]; exact hab)
  have h₃ := hf.2 h₀ h₁ ha hb hab
  simp only [smul_eq_mul] at h₂ h₃
  rw [show s / (r + s) * x + r / (r + s) * (x + r + s) = x + r by
    field_simp; ring] at h₂
  rw [show r / (r + s) * x + s / (r + s) * (x + r + s) = x + s by
    field_simp; ring] at h₃
  apply (add_le_add h₂ h₃).trans_eq
  linear_combination (f x + f (x + r + s)) * hab
end Thermal.Stability.Rate
