/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularCalculus
public import Thermal.RotateLimit

@[expose] public section

/-!
# Removing the angular pole by exchanging two coordinates
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Polynomial

/-- Matrix element of a pair of polynomials. -/
def bracket (p q : MvPolynomial (Fin n) ℂ) (x : Fin n → Circle) : ℂ :=
  conj (val p x) * val q x

/-- Antisymmetric part of an endomorphism evaluated at a torus point. -/
def skew (A : Module.End ℂ (MvPolynomial (Fin n) ℂ)) (p q : MvPolynomial (Fin n) ℂ)
    (x : Fin n → Circle) : ℂ :=
  bracket p (A q) x - bracket (A p) q x

/-- Angular reflection term. -/
def reflect (i j : Fin n) : Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
  (LinearMap.mulLeft ℂ (X i)).comp (swapQuot i j)

theorem bracket_cont (p q : MvPolynomial (Fin n) ℂ) : Continuous (bracket p q) :=
  (val_cont p).conj.mul (val_cont q)

theorem skew_cont (A : Module.End ℂ (MvPolynomial (Fin n) ℂ)) (p q : MvPolynomial (Fin n) ℂ) :
    Continuous (skew A p q) :=
  (bracket_cont _ _).sub (bracket_cont _ _)

private def coeff (ε : ℝ) (z w : Circle) :=
  (z : ℂ) * conj ((z : ℂ) - w) / ((dist z w ^ 2 + ε : ℝ) : ℂ)

private theorem coeff_swap (ε : ℝ) (z w : Circle) : conj (coeff ε z w) = coeff ε w z := by
  have hz : (z : ℂ) * conj (z : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  have hw : (w : ℂ) * conj (w : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  simp only [coeff, map_div₀, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
    dist_comm w z, map_sub]
  rw [mul_sub, mul_sub, mul_comm (conj (z : ℂ)) (z : ℂ), hz, hw, mul_comm]

private theorem drift_eq (ε : ℝ) (z w : Circle) :
    drift ε z w = coeff ε z w - conj (coeff ε z w) := by
  rw [coeff_swap]
  simp only [drift, coeff, dist_comm w z, map_sub]
  ring

private theorem reflect_eval (ε : ℝ) (i j : Fin n) (p : MvPolynomial (Fin n) ℂ)
    (x : Fin n → Circle) :
    (ratio ε (x i) (x j) : ℂ) * val (reflect i j p) x =
      coeff ε (x i) (x j) * (val p x - val p (x ∘ Equiv.swap i j)) := by
  let z := fun k => (x k : ℂ)
  have hs := congrArg (eval z) (swapQuot_spec i j p)
  rw [map_mul, map_sub, eval_X, eval_X, map_sub, eval_rename] at hs
  have he : val p x - val p (x ∘ Equiv.swap i j) =
      ((x i : ℂ) - x j) * eval z (swapQuot i j p) := hs.symm
  have hd : ((dist (x i) (x j) ^ 2 : ℝ) : ℂ) =
      ((x i : ℂ) - x j) * conj ((x i : ℂ) - x j) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← dist_eq_norm]
    rfl
  rw [he, ratio, Complex.ofReal_div, hd, coeff]
  have heval : val (reflect i j p) x = (x i : ℂ) * eval z (swapQuot i j p) := by
    unfold val reflect
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, map_mul, eval_X]
  rw [heval]
  ring

private theorem skew_eval (ε : ℝ) (i j : Fin n) (p q : MvPolynomial (Fin n) ℂ)
    (x : Fin n → Circle) :
    (ratio ε (x i) (x j) : ℂ) * skew (reflect i j) p q x =
      conj (val p x) * (coeff ε (x i) (x j) * (val q x - val q (x ∘ Equiv.swap i j))) -
        conj (coeff ε (x i) (x j) * (val p x - val p (x ∘ Equiv.swap i j))) * val q x := by
  rw [← reflect_eval, ← reflect_eval, skew, bracket, bracket, map_mul, Complex.conj_ofReal]
  ring

private theorem weak_pair (ε : ℝ) (i j : Fin n) (p q : MvPolynomial (Fin n) ℂ)
    (x : Fin n → Circle) :
    let y := x ∘ Equiv.swap i j
    drift ε (x i) (x j) * bracket p q x + drift ε (y i) (y j) * bracket p q y =
      (ratio ε (x i) (x j) : ℂ) * skew (reflect i j) p q x +
        (ratio ε (y i) (y j) : ℂ) * skew (reflect i j) p q y := by
  dsimp only
  have ht : x ∘ Equiv.swap i j ∘ Equiv.swap i j = x := by ext; simp
  rw [skew_eval, skew_eval, drift_eq, drift_eq]
  simp only [bracket, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Function.comp_assoc, ht, map_mul, map_sub, coeff_swap]
  ring

theorem drift_cont {ε : ℝ} (he : 0 < ε) (i j : Fin n) :
    Continuous fun x : Fin n → Circle => drift ε (x i) (x j) := by
  unfold drift
  have hz (k : Fin n) : Continuous fun x : Fin n → Circle => (x k : ℂ) :=
    continuous_subtypeVal.comp (continuous_apply k)
  have hd : Continuous fun x : Fin n → Circle => dist (x i) (x j) ^ 2 + ε :=
    (((continuous_apply i).dist (continuous_apply j)).pow 2).add continuous_const
  exact (((hz i).sub (hz j)).conj.mul ((hz i).add (hz j))).div
    (Complex.continuous_ofReal.comp hd) (fun x => Complex.ofReal_ne_zero.mpr (by positivity))

private theorem integral_exchange (ν : Measure Circle) [IsFiniteMeasure ν]
    (σ : Equiv.Perm (Fin n)) {f g : (Fin n → Circle) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, f x + f (x ∘ σ) = g x + g (x ∘ σ)) :
    (∫ x, f x ∂Measure.pi (fun _ => ν)) = ∫ x, g x ∂Measure.pi (fun _ => ν) := by
  have hc : Continuous fun x : Fin n → Circle => x ∘ σ :=
    continuous_pi fun i => continuous_apply (σ i)
  have h := integral_congr_ae (μ := Measure.pi (fun _ => ν)) (ae_of_all _ he)
  have hf' : Continuous fun x => f (x ∘ σ) := hf.comp hc
  have hg' : Continuous fun x => g (x ∘ σ) := hg.comp hc
  rw [integral_add (int_cont hf) (int_cont hf'),
    integral_add (int_cont hg) (int_cont hg'), integral_perm, integral_perm] at h
  rw [← two_mul, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- Averaging over a transposition replaces the drift by a bounded factor
times a polynomial, before removal of the perturbation. -/
theorem drift_integral (ν : Measure Circle) [IsFiniteMeasure ν]
    {γ ε : ℝ} (hγ : 0 < γ) (he : 0 < ε) (i j : Fin n) (p q : MvPolynomial (Fin n) ℂ) :
    (∫ x, (smoothWeight γ ε x : ℂ) * drift ε (x i) (x j) * bracket p q x
      ∂Measure.pi (fun _ => ν)) =
      ∫ x, (smoothWeight γ ε x : ℂ) * (ratio ε (x i) (x j) : ℂ) * skew (reflect i j) p q x
        ∂Measure.pi (fun _ => ν) := by
  have hw : Continuous fun x : Fin n → Circle => (smoothWeight γ ε x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_smoothWeight hγ ε)
  have hd : Continuous fun x : Fin n → Circle => dist (x i) (x j) ^ 2 :=
    ((continuous_apply i).dist (continuous_apply j)).pow 2
  have hr : Continuous fun x : Fin n → Circle => (ratio ε (x i) (x j) : ℂ) := by
    unfold ratio
    exact Complex.continuous_ofReal.comp
      (hd.div (hd.add continuous_const) (fun _ => by positivity))
  refine integral_exchange ν (Equiv.swap i j) ((hw.mul (drift_cont he i j)).mul (bracket_cont p q))
    ((hw.mul hr).mul (skew_cont (reflect i j) p q)) fun x => ?_
  rw [smoothWeight_perm γ he.le]
  simp only [mul_assoc, ← mul_add]
  exact congrArg (fun z : ℂ => (smoothWeight γ ε x : ℂ) * z) (weak_pair ε i j p q x)


end Thermal.Angle
