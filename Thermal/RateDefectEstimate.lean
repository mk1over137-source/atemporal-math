/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectBound

@[expose] public section

/-!
# Paying for the two measured moments

Each measured profile is kept separate up to the application of
the two entropy tests. The parameter s is unrestricted above.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {f g : Circle → ℝ}
  {m : ℕ} {a b : ℂ} {d H s : ℝ}

theorem group_moment (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (df : Profile ν f) (dg : Profile ν g)
    (hf : (∫ z, f z ∂ν) = 1) (hg : (∫ z, g z ∂ν) = m)
    (hh : relative ν f (poissonP a) + relative ν g (fun z => m * poissonP b z) ≤ H)
    (hd : 0 < d) (hd' : d ≤ 1) (h₁ : ‖pole (-south d) a‖ ≤ 1 / 2)
    (h₂ : ‖pole (south d) b‖ ≤ 1 / 2) (hs : 0 < s) :
    chordMoment ν 1 f + chordMoment ν (-1) g ≤
      H / s + 8 * ((m : ℝ) + 1) * exp (4 * s) * d := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht : Continuous (fun z => m * poissonP b z) :=
    continuous_const.mul (poissonP_continuous hb)
  have ht' : (∫ z, g z ∂ν) = ∫ z, m * poissonP b z ∂ν := by
    rw [integral_const_mul, poissonP_mass ν hν hb, mul_one, hg]
  have hl := moment_tilt 1 df (poissonP_continuous ha) (poissonP_pos ha)
    (hf.trans (poissonP_mass ν hν ha).symm) hs
  have hr := moment_tilt (-1) dg ht (fun z => mul_pos hm' (poissonP_pos hb z)) ht' hs
  rw [chordMoment_scale] at hr
  obtain ⟨h₃, h₄⟩ := fitted_moments hν hd hd' ha hb h₁ h₂
  have he := (exp_pos (4 * s)).le
  have hu := div_le_div_of_nonneg_right hh hs.le
  rw [add_div] at hu
  linarith only [hl, hr, hu, mul_le_mul_of_nonneg_left h₃ he,
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg hm'.le he)]
end Thermal.Stability.Rate
