/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PoissonFields
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

/-!
# Smoothness in the angular variable
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace Thermal.Poisson

/-- Parametrized positive Fourier series. -/
def series (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' k, a k * (Circle.exp x : ℂ) ^ (k + 1)

/-- Multiplication by the positive angular frequencies times i. -/
def freq (a : ℕ → ℂ) (k : ℕ) : ℂ := a k * ((k : ℂ) + 1) * Complex.I

theorem freq_norm (a : ℕ → ℂ) (k : ℕ) :
    ‖freq a k‖ = ((k : ℝ) + 1) * ‖a k‖ := by
  have he : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [freq, norm_mul, norm_mul, he, Complex.norm_I, mul_one, mul_comm]

private theorem angle_step (a : ℕ → ℂ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => a k * (Circle.exp y : ℂ) ^ (k + 1))
      (freq a k * (Circle.exp x : ℂ) ^ (k + 1)) x := by
  have h : HasDerivAt (fun y : ℝ => (Circle.exp y : ℂ))
      ((Circle.exp x : ℂ) * Complex.I) x := by
    rw [show (fun y : ℝ => (Circle.exp y : ℂ)) = circleMap 0 1 by
      funext y; simp [circleMap, Circle.coe_exp]]
    simpa [circleMap, Circle.coe_exp] using hasDerivAt_circleMap 0 1 x
  refine ((h.pow (k + 1)).const_mul (a k)).congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, freq, pow_succ]
  ring

theorem series_summable {a : ℕ → ℂ} (ha : Summable fun k => ‖a k‖) (x : ℝ) :
    Summable fun k => a k * (Circle.exp x : ℂ) ^ (k + 1) := by
  apply Summable.of_norm_bounded ha
  intro k
  simp [norm_pow]

theorem series_deriv {a : ℕ → ℂ} (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖a k‖) (x : ℝ) :
    HasDerivAt (series a) (series (freq a) x) x := by
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k y => a k * (Circle.exp y : ℂ) ^ (k + 1))
    (g' := fun k y => freq a k * (Circle.exp y : ℂ) ^ (k + 1)) hb isOpen_univ
    isPreconnected_univ (fun k y _ => angle_step a k y) ?_ (mem_univ x)
    (series_summable ha x) (mem_univ x)
  intro k y _
  simp [freq_norm, norm_pow]

theorem series_smooth {a : ℕ → ℂ}
    (ha : ∀ m : ℕ, Summable fun k : ℕ => ((k : ℝ) + 1) ^ m * ‖a k‖) :
    ContDiff ℝ ∞ (series a) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing a with
  | zero =>
    have h := series_deriv (a := a) (by simpa using ha 0) (by simpa using ha 1)
    simpa using (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt)
  | succ m ih =>
    have h := series_deriv (a := a) (by simpa using ha 0) (by simpa using ha 1)
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (h x).differentiableAt, by simp, ?_⟩
    rw [show deriv (series a) = series (freq a) from funext fun x => (h x).deriv]
    refine ih (fun j => ?_)
    simpa only [freq_norm, pow_succ, mul_assoc] using ha (j + 1)

theorem p_smooth {t : ℕ → ℂ} {s : ℝ}
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (n : ℕ) (hs : 0 < s) : ContDiff ℝ ∞ (fun a : ℝ => p n t s (Circle.exp a)) := by
  have he (a : ℝ) : p n t s (Circle.exp a) =
      1 + 2 / (n : ℝ) * (series (radialMode t s) a).re := by
    rw [p, ite_eq_left hs, series, Complex.re_tsum (series_summable (summable_norm_radialMode ht hs) a)]
  simp_rw [he]
  exact contDiff_const.add (contDiff_const.mul
    (Complex.reCLM.contDiff.comp (series_smooth (radial_summable ht hs))))

theorem V_smooth {t : ℕ → ℂ} {s : ℝ}
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) : ContDiff ℝ ∞ (fun a : ℝ => V t s (Circle.exp a)) := by
  have he (a : ℝ) : V t s (Circle.exp a) =
      (series (abelMode t s) a).re := by
    rw [V, ite_eq_left hs, series, Complex.re_tsum (series_summable (summable_abelMode ht hs) a)]
  simp_rw [he]
  exact Complex.reCLM.contDiff.comp (series_smooth (abel_summable ht hs))

end Thermal.Poisson
