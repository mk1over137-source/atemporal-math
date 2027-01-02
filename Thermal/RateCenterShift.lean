/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceMass

@[expose] public section

/-!
# Exact chord distances for a real shift
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {d : ℝ}

theorem south_chords (hd : 0 < d) (hu : d ≤ 1) (z : Circle) :
    let T := shift (south_interior hd hu)
    let D := ‖1 - south d * (z : ℂ)‖
    dist (T z) (-1) = (2 - d) * dist z (-1) / D ∧
    dist (T z) 1 = d * dist z 1 / D := by
  have hn : 1 - south d * (z : ℂ) ≠ 0 := denominator (south_interior hd hu) (Circle.norm_coe z).le
  have hc : conj (south d) = south d := by simp [south]
  constructor
  · have e : (z : ℂ) - south d - (1 - south d * (z : ℂ)) * (-1) =
        ((2 - d : ℝ) : ℂ) * ((z : ℂ) - (-1)) := by
      unfold south
      push_cast
      ring
    change dist (phi (south d) z) (-1 : ℂ) = _ * dist (z : ℂ) (-1) / _
    rw [dist_eq_norm, phi, hc, div_sub' hn, e, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 2 - d), dist_eq_norm]
  · have e : (z : ℂ) - south d - (1 - south d * (z : ℂ)) * 1 =
        (d : ℂ) * ((z : ℂ) - 1) := by
      unfold south
      push_cast
      ring
    change dist (phi (south d) z) (1 : ℂ) = _ * dist (z : ℂ) 1 / _
    rw [dist_eq_norm, phi, hc, div_sub' hn, e, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hd.le, dist_eq_norm]
end Thermal.Stability.Rate
