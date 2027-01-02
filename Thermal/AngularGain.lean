/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularTails
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Pointwise sum of the marginal shift tests
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Outer Thermal.Poisson

variable {t : ℕ → ℂ} {s : ℝ}

/-- Evaluate the coefficient sequence one term at a time. -/
def wave (c : ℕ → ℂ) (z : Circle) (j : ℕ) : ℂ := c j * (z : ℂ)^j

theorem wave_norm (c : ℕ → ℂ) (z : Circle) (j : ℕ) : ‖wave c z j‖ = ‖c j‖ := by
  simp [wave, norm_pow, Circle.norm_coe]

private theorem wave_coeff (hn : 0 < n) (hs : 0 < s)
    (hw : Summable fun k => ‖radialMode t s k‖) (B : Factor (p n t s)) (z : Circle) (k : ℕ) :
    let x := wave B.b.coeff z
    HasSum (fun j : ℕ => conj (x j) * x (j+(k+1)))
      (radialMode t s k / n * (z : ℂ)^(k+1)) := by
  refine ((factor_coeff hn hs hw B k).mul_right ((z : ℂ)^(k+1))).congr_fun fun j => ?_
  have he : conj ((z : ℂ)^j) * (z : ℂ)^j = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, Circle.norm_coe]
    simp
  simp only [wave, pow_add _ j, map_mul]
  linear_combination (conj (B.b.coeff j) * B.b.coeff (j+(k+1)) * (z : ℂ)^(k+1)) * he

private theorem crossed_real (hn : 0 < n) (hs : 0 < s)
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (B : Factor (p n t s)) (z : Circle) :
    HasSum (fun k => (crossed (wave B.b.coeff z) k).re) (-p' n t s z / 2) := by
  have hw : Summable fun k => ‖radialMode t s k‖ := by simpa using radial_summable ht hs 0
  have hc := crossed_sum (x := wave B.b.coeff z)
    (by simpa only [wave_norm] using B.b.finite)
    (by simp_rw [wave_norm]; exact B.b.degree) (wave_coeff hn hs hw B z)
  have h := (Complex.hasSum_re hc).summable
  rw [h.hasSum_iff, (Complex.hasSum_re hc).tsum_eq]
  let y := fun k : ℕ => ((k+1 : ℕ) : ℂ) * (radialMode t s k / n * (z : ℂ)^(k+1))
  have hy : Summable y := by
    refine Summable.of_norm_bounded ((radial_summable ht hs 1).div_const n) fun k => ?_
    simp only [y, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Circle.norm_coe,
      one_pow, mul_one, pow_one]
    push_cast
    rw [mul_div_assoc]
  rw [← (Complex.hasSum_re hy.hasSum).tsum_eq, p', neg_neg,
    show ∀ u v : ℝ, 2 / u * v / 2 = v / u from fun u v => by ring, ← tsum_div_const]
  refine tsum_congr fun k => ?_
  simp [y, div_mul_eq_mul_div, mul_div_assoc]
  left
  ring

/-- A single test contributes twice the real pairing minus its cost. -/
def gain (u : ℂ) : ℝ := 2 * u.re - ‖u‖ ^ 2

private theorem gain_fraction (b c u : ℂ) (h : c + u = b) :
    gain (u / b) = ((conj b * u).re + (conj c * u).re) / ‖b‖ ^ 2 := by
  have hc : c = b - u := by rw [← h, add_sub_cancel_right]
  rw [hc, map_sub, sub_mul, Complex.sub_re, mul_comm (conj u), Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, gain, norm_div, div_pow, Complex.div_re,
    Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem euler_rem {f : Circle → ℂ} (b : Series f) (z : Circle) :
    HasSum (rem (wave b.coeff z)) (b.euler z) := by
  have h := rem_sum (x := wave b.coeff z) (by simp_rw [wave_norm]; exact b.degree)
  simpa only [Series.euler, wave, mul_assoc] using h

/-- The ratio of a Taylor remainder to the full outer function. -/
def ratioTerm {p : Circle → ℝ} (B : Factor p) (z : Circle) (k : ℕ) :=
  rem (wave B.b.coeff z) k / Complex.exp (B.g z)

/-- This is the marginal contribution to the flow. It depends only on the
input and does not require the outer factor of the tilted marginal. -/
theorem marginal_sum (hn : 0 < n) (hs : 0 < s)
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (B : Factor (p n t s)) (z : Circle) :
    HasSum (fun k => gain (ratioTerm B z k)) ((B.a.euler z).re - p' n t s z / p n t s z / 2) := by
  let b := Complex.exp (B.g z)
  have he : (conj b * B.b.euler z).re = p n t s z * (B.a.euler z).re := by
    rw [B.scale, ← mul_assoc, show Complex.exp (B.g z) = b from rfl, mul_comm (conj b),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (· * (B.a.euler z).re) (B.modulus z)
  have h := ((Complex.hasSum_re ((euler_rem B.b z).mul_left (conj b))).add
    (crossed_real hn hs ht B z)).div_const (‖b‖ ^ 2)
  have hp : 0 < p n t s z := (B.modulus z) ▸ pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) _
  have ha : ‖b‖ ^ 2 = p n t s z := B.modulus z
  rw [he, ha, show (p n t s z * (B.a.euler z).re + -p' n t s z / 2) / p n t s z =
    (B.a.euler z).re - p' n t s z / p n t s z / 2 by field_simp; ring] at h
  refine h.congr_fun fun k => ?_
  unfold ratioTerm crossed
  rw [← ha]
  exact gain_fraction _ _ _ (((B.b.eval z).summable.sum_add_tsum_nat_add (k+1)).trans
    (B.b.eval z).tsum_eq)

end Thermal.Angle
