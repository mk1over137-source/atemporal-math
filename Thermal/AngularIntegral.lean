/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularWeak
public import Thermal.Rotate
public import Thermal.Weighted

@[expose] public section

/-!
# An integral identity with the singularity removed
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Polynomial

/-- Euler derivative in a single variable. -/
def euler (i : Fin n) : Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
  (LinearMap.mulLeft ℂ (X i)).comp (pderiv i).toLinearMap

variable (i : Fin n) (p q : MvPolynomial (Fin n) ℂ)

private theorem conj_hd {f : ℝ → ℂ} {d : ℂ} (h : HasDerivAt f (I * d) 0) :
    HasDerivAt (fun t => conj (f t)) (-I * conj d) 0 := by
  have hp := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    map_mul, Complex.conj_I] using hp

private theorem euler_deriv (x : Fin n → Circle) :
    HasDerivAt (fun t => val p (rot i t x)) (I * val (euler i p) x) 0 := by
  rw [euler, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  exact val_deriv p i x

private theorem bracket_deriv (x : Fin n → Circle) :
    HasDerivAt (fun t => bracket p q (rot i t x)) (I * skew (euler i) p q x) 0 := by
  have h := (conj_hd (euler_deriv i p x)).mul (euler_deriv i q x)
  simp only [Pi.mul_def, rot_zero] at h
  refine h.congr_deriv ?_
  unfold skew bracket
  ring

private def term (γ ε : ℝ) (j : Fin n) (x : Fin n → Circle) : ℂ :=
  (smoothWeight γ ε x : ℂ) * drift ε (x i) (x j) * bracket p q x

private def rate (γ ε : ℝ) (x : Fin n → Circle) : ℂ :=
  (smoothWeight γ ε x : ℂ) * skew (euler i) p q x +
    (γ : ℂ) * ∑ j ∈ Finset.univ.erase i, term i p q γ ε j x

private theorem rate_deriv (γ : ℝ) {ε : ℝ} (he : 0 < ε) (x : Fin n → Circle) :
    HasDerivAt (fun t => (smoothWeight γ ε (rot i t x) : ℂ) * bracket p q (rot i t x))
      (I * rate i p q γ ε x) 0 := by
  have h := (smoothWeight_deriv γ he i x).mul (bracket_deriv i p q x)
  simp only [Pi.mul_def, rot_zero] at h
  unfold rate term
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  convert h using 1
  ring

private theorem term_cont {γ ε : ℝ} (hγ : 0 < γ) (he : 0 < ε) (j : Fin n) :
    Continuous (term i p q γ ε j) :=
  ((Complex.continuous_ofReal.comp (continuous_smoothWeight hγ ε)).mul
    (drift_cont he i j)).mul (bracket_cont p q)

private theorem rate_integral (ν : Measure Circle) [ν.IsHaarMeasure]
    {γ ε : ℝ} (hγ : 0 < γ) (he : 0 < ε) :
    (∫ x, rate i p q γ ε x ∂Measure.pi (fun _ => ν)) = 0 := by
  have hw : Continuous fun x : Fin n → Circle => (smoothWeight γ ε x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_smoothWeight hγ ε)
  have hr : Continuous (rate i p q γ ε) :=
    (hw.mul (skew_cont (euler i) p q)).add
      (continuous_const.mul (continuous_finsetSum _ fun j _ => term_cont i p q hγ he j))
  have h := integral_rot_deriv ν i (hw.mul (bracket_cont p q)) (continuous_const.mul hr)
    (rate_deriv i p q γ he)
  simp only [Pi.mul_apply, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- Integration by parts for a strictly positive perturbation. -/
theorem smooth_adjoint (ν : Measure Circle) [ν.IsHaarMeasure]
    {γ ε : ℝ} (hγ : 0 < γ) (he : 0 < ε) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    (∫ x, (smoothWeight γ ε x : ℂ) * skew (euler i) p q x ∂μ) +
      (γ : ℂ) * ∑ j ∈ Finset.univ.erase i, (∫ x, (smoothWeight γ ε x : ℂ) *
        (ratio ε (x i) (x j) : ℂ) * skew (reflect i j) p q x ∂μ) = 0 := by
  have hw : Continuous fun x : Fin n → Circle => (smoothWeight γ ε x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_smoothWeight hγ ε)
  have ht := continuous_finsetSum (Finset.univ.erase i) fun j _ => term_cont i p q hγ he j
  have h := rate_integral i p q ν hγ he
  unfold rate at h
  rw [integral_add, integral_const_mul,
    integral_finsetSum _ (fun j _ => int_cont (term_cont i p q hγ he j))] at h
  · unfold term at h
    simp_rw [drift_integral ν hγ he i] at h
    exact h
  · exact int_cont (hw.mul (skew_cont (euler i) p q))
  · exact (int_cont ht).const_mul _

/-- The unperturbed weighted integral of a continuous matrix element. -/
def moment (ν : Measure Circle) (γ : ℝ) (f : (Fin n → Circle) → ℂ) :=
  ∫ x, ((chordProduct x ^ (2 * γ) : ℝ) : ℂ) * f x ∂Measure.pi (fun _ => ν)

/-- A singularity-free identity for the original Vandermonde weight. -/
theorem moment_balance (ν : Measure Circle) [ν.IsHaarMeasure] {γ : ℝ} (hγ : 0 < γ) :
    moment ν γ (skew (euler i) p q) +
      (γ : ℂ) * ∑ j ∈ Finset.univ.erase i, moment ν γ (skew (reflect i j) p q) = 0 := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  have h := tendsto_finsetSum (Finset.univ.erase i)
    (f := fun j ε => ∫ x, (smoothWeight γ ε x : ℂ) * (ratio ε (x i) (x j) : ℂ) *
      skew (reflect i j) p q x ∂μ)
    (a := fun j => moment ν γ (skew (reflect i j) p q))
    (fun j hj => tendsto_ratio_weight ν hγ (skew_cont (reflect i j) p q) i j
      (Finset.ne_of_mem_erase hj).symm)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_weight ν hγ (skew_cont (euler i) p q)).add (h.const_mul (γ : ℂ)))
    tendsto_const_nhds ?_
  exact Filter.eventually_of_mem self_mem_nhdsWithin fun _ he =>
    smooth_adjoint i p q ν hγ he

end Thermal.Angle
