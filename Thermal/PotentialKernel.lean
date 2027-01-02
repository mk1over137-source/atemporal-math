/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PoissonFields
public import Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-!
# Poisson kernel for radius exp(-s) on the unit circle
-/

open Real MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Poisson

/-- Poisson kernel with the first argument the direction of the interior point. -/
def kernel (s : ℝ) (x y : Circle) : ℝ :=
  (1 - exp (-s) ^ 2) / ‖(y : ℂ) - exp (-s) * (x : ℂ)‖ ^ 2

theorem radius_lt {s : ℝ} (hs : 0 < s) : exp (-s) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)

theorem chord_ne {s : ℝ} (hs : 0 < s) (x y : Circle) :
    (y : ℂ) - exp (-s) * (x : ℂ) ≠ 0 := by
  refine sub_ne_zero.mpr fun h => ?_
  have hx := congrArg norm h
  simp only [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
    mul_one] at hx
  exact (radius_lt hs).ne' hx

theorem kernel_pos {s : ℝ} (hs : 0 < s) (x y : Circle) : 0 < kernel s x y := by
  have h := radius_lt hs
  have h' := norm_pos_iff.mpr (chord_ne hs x y)
  exact div_pos (by nlinarith [exp_pos (-s)]) (sq_pos_of_pos h')

theorem kernel_continuous {s : ℝ} (hs : 0 < s) :
    Continuous fun z : Circle × Circle => kernel s z.1 z.2 := by
  have h : Continuous (fun z : Circle × Circle =>
      ‖(z.2 : ℂ) - exp (-s) * (z.1 : ℂ)‖ ^ 2) := by fun_prop
  exact continuous_const.div h fun z => pow_ne_zero 2 (norm_ne_zero_iff.mpr (chord_ne hs z.1 z.2))

end Thermal.Poisson
