/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PotentialKernel

@[expose] public section

/-!
# Poisson kernel and the power series for the regularized density
-/

open Real MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Poisson

variable {s : ℝ}

theorem norm_mode (s : ℝ) (x y : Circle) :
    ‖↑(exp (-s)) * (x : ℂ) * conj (y : ℂ)‖ = exp (-s) := by
  simp [Complex.norm_exp]

theorem kernel_hasSum (hs : 0 < s) (x y : Circle) :
    HasSum (fun k : ℕ => ((↑(exp (-s)) * (x : ℂ) * conj (y : ℂ)) ^ (k+1)).re)
      ((kernel s x y - 1) / 2) := by
  let w := ↑(exp (-s)) * (x : ℂ)
  let z := w * conj (y : ℂ)
  have hz : ‖z‖ < 1 := (norm_mode s x y).trans_lt (radius_lt hs)
  have hnz : 1 - z ≠ 0 := sub_ne_zero.mpr fun h => hz.ne (by rw [← h, norm_one])
  have hk : kernel s x y = poissonKernel 0 w y := by
    simp [kernel, poissonKernel_def, w, Complex.norm_exp]
  have hy : (y : ℂ) * z = w := by
    rw [show (y : ℂ) * z = w * ((y : ℂ) * conj (y : ℂ)) by unfold z; ring]
    simp [Complex.mul_conj]
  have he : herglotzRieszKernel 0 w y = 1 + 2 * ((1 - z)⁻¹ * z) := by
    rw [herglotzRieszKernel_def, sub_zero, sub_zero, ← hy]
    have hn : (y : ℂ) - y * z ≠ 0 := by rw [hy]; exact chord_ne hs x y
    field_simp
    ring
  rw [hk, poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, he]
  rw [show ((1 + 2 * ((1 - z)⁻¹ * z)).re - 1) / 2 = ((1 - z)⁻¹ * z).re by
    simp [Complex.mul_re]]
  simpa only [z, w, pow_succ] using
    Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hz).mul_right z)

end Thermal.Poisson
