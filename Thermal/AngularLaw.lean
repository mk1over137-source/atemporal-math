/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularDisk

@[expose] public section

/-!
# Reading degree tests as expectations of scalar functions
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Weighted

variable (ν : Measure Circle) {γ : ℝ}

/-- The weighted measure before division by the two partition constants. -/
def law (γ : ℝ) (f : Boundary n) :=
  (Measure.pi fun _ : Fin n => ν).withDensity fun x =>
    ENNReal.ofReal (chordProduct x ^ (2 * γ) * ‖f x‖ ^ 2)

theorem law_finite [IsFiniteMeasure ν] (hγ : 0 ≤ γ) (f : Boundary n) :
    IsFiniteMeasure (law ν γ f) :=
  isFiniteMeasure_withDensity_ofReal
    (((continuous_weight hγ).mul (f.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

theorem law_integral (hγ : 0 ≤ γ) (f : Boundary n)
    (h : (Fin n → Circle) → ℝ) :
    ∫ x, h x ∂law ν γ f =
      ∫ x, chordProduct x ^ (2 * γ) * ‖f x‖ ^ 2 * h x ∂Measure.pi (fun _ => ν) := by
  have hc : Continuous fun x => chordProduct x ^ (2 * γ) * ‖f x‖ ^ 2 :=
    (continuous_weight hγ).mul (f.continuous.norm.pow 2)
  rw [law, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (chordProduct_nonneg x) _)
      (sq_nonneg _)), smul_eq_mul])

theorem dot_integral [IsFiniteMeasure ν] (hγ : 0 ≤ γ) (f g : Boundary n) :
    dot ν γ f g = ∫ x, chordProduct x ^ (2 * γ) * (conj (f x) * g x).re
      ∂Measure.pi (fun _ => ν) := by
  have hc := ((Complex.continuous_ofReal.comp (continuous_weight hγ)).mul
    f.continuous.conj).mul g.continuous
  unfold dot
  refine (integral_re (μ := Measure.pi fun _ : Fin n => ν) (int_cont hc)).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ((((chordProduct x ^ (2 * γ) : ℝ) : ℂ) * conj (f x) * g x).re) = _
  simp only [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem dot_right [IsFiniteMeasure ν] (hγ : 0 ≤ γ) (f u : Boundary n) :
    dot ν γ f (f * u) = ∫ x, (u x).re ∂law ν γ f := by
  rw [dot_integral ν hγ, law_integral ν hγ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [mul_apply, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]

theorem dot_both [IsFiniteMeasure ν] (hγ : 0 ≤ γ) (f u : Boundary n) :
    dot ν γ (f * u) (f * u) = ∫ x, ‖u x‖ ^ 2 ∂law ν γ f := by
  rw [dot_integral ν hγ, law_integral ν hγ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    mul_apply, norm_mul, mul_pow, mul_assoc]

/-- Scalar contribution of one frequency of the potential. -/
def collective (w : ℂ) (k : ℕ) (x : Fin n → Circle) : ℝ :=
  2 * (∑ i, (w * (x i : ℂ)^(k+1)).re) - ‖w‖ ^ 2

theorem Z_eval (i : Fin n) (k : ℕ) (x : Fin n → Circle) :
    Z i k x = (x i : ℂ)^(k+1) := by
  change eval _ (X i ^ (k+1)) = _
  rw [map_pow, eval_X]

theorem trial_scalar [IsFiniteMeasure ν] (hγ : 0 ≤ γ) (f : Boundary n)
    (w : ℂ) (k : ℕ) (v : Fin n → Boundary n)
    (r : Circle → ℂ) (hv : ∀ (i : Fin n) (x : Fin n → Circle), (x i : ℂ)^(k+1) * v i x = r (x i)) :
    trial ν γ f (f * ContinuousMap.const _ w) (fun i => f * v i) k =
      γ * (∫ x, collective w k x ∂law ν γ f) +
        (1 - γ) * ∑ i : Fin n, (∫ x, gain (r (x i)) ∂law ν γ f) := by
  let μ := law ν γ f
  let := law_finite ν hγ f
  have hi (u : Boundary n) : Integrable (fun x => (u x).re) μ :=
    u.continuous.re.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (u : Boundary n) : Integrable (fun x => ‖u x‖ ^ 2) μ :=
    (u.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold trial
  simp_rw [mul_left_comm (Z _ _) f, dot_right ν hγ, dot_both ν hγ]
  congr 2
  · rw [← integral_finsetSum _ (fun i _ => hi (Z i k * ContinuousMap.const _ w)),
      ← integral_const_mul, ← integral_sub]
    · simp only [μ, collective, mul_apply, Z_eval, ContinuousMap.const_apply, mul_comm _ w]
    · exact (integrable_finsetSum _ fun i _ => hi _).const_mul _
    · exact hn _
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul, ← integral_sub ((hi _).const_mul _) (hn _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [gain, mul_apply, Z_eval, ← hv i x, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]

end Thermal.Angle
