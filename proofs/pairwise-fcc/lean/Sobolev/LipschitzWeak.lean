/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.DeGiorgi.SobolevSpace
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Weak derivatives of Lipschitz functions

A Lipschitz function `v : ℝᵈ → ℝ` has weak partial derivatives `x ↦ fderiv ℝ v x eᵢ` on every
open set (Rademacher; integration by parts from `LipschitzWith.integral_lineDeriv_mul_eq`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Sobolev

open DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The directional derivative `x ↦ fderiv ℝ v x e` is measurable (for any `v`). -/
theorem measurable_fderiv_apply_dir {v : E → ℝ} (e : E) :
    Measurable fun x => fderiv ℝ v x e :=
  measurable_fderiv_apply_const ℝ v e

/-- The directional derivative of a `K`-Lipschitz function is bounded by `K ‖e‖`. -/
theorem LipschitzWith.abs_fderiv_apply_le {v : E → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v)
    (x e : E) : |fderiv ℝ v x e| ≤ K * ‖e‖ := by
  have h := (fderiv ℝ v x).le_opNorm e
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hv) (norm_nonneg _))

/-- The partial derivatives of a `K`-Lipschitz function are bounded by `K`. -/
theorem LipschitzWith.abs_fderiv_single_le {v : E → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v)
    (x : E) (i : Fin d) : |fderiv ℝ v x (EuclideanSpace.single i 1)| ≤ K := by
  simpa using LipschitzWith.abs_fderiv_apply_le hv x (EuclideanSpace.single i 1)

/-- The classical a.e. partial derivatives of a Lipschitz function are its weak partial
derivatives on every open set. -/
theorem LipschitzWith.hasWeakPartialDeriv_fderiv {v : E → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v)
    {Ω : Set E} (_hΩ : IsOpen Ω) (i : Fin d) :
    HasWeakPartialDeriv i (fun x => fderiv ℝ v x (EuclideanSpace.single i 1)) v Ω := by
  intro φ hφ hφc hφΩ
  set e : E := EuclideanSpace.single i 1
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  obtain ⟨D, hφL⟩ : ∃ D, LipschitzWith D φ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  have h1 : ∫ x in Ω, v x * fderiv ℝ φ x e = ∫ x, v x * fderiv ℝ φ x e := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (hφΩ (tsupport_fderiv_subset ℝ h))
    rw [image_eq_zero_of_notMem_tsupport hx']
    simp
  have h2 : ∫ x in Ω, fderiv ℝ v x e * φ x = ∫ x, fderiv ℝ v x e * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx' : x ∉ tsupport φ := fun h => hx (hφΩ h)
    rw [image_eq_zero_of_notMem_tsupport hx']
    simp
  have h3 : ∫ x, fderiv ℝ v x e * φ x = ∫ x, lineDeriv ℝ v x e * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hv.ae_differentiableAt (μ := volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  have h4 := hv.integral_lineDeriv_mul_eq (μ := volume) hφL hφc e
  simp_rw [(hφd _).lineDeriv_eq_fderiv, map_neg, neg_mul, integral_neg] at h4
  rw [h1, h2, h3, h4, neg_neg]
  simp_rw [mul_comm (v _)]

/-- Vector version: the gradient of a Lipschitz function (built from its classical a.e. partial
derivatives) is its weak gradient on every open set. -/
theorem LipschitzWith.hasWeakGrad_fderiv {v : E → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v)
    {Ω : Set E} (hΩ : IsOpen Ω) :
    HasWeakGrad (fun x => (WithLp.equiv 2 (Fin d → ℝ)).symm
      (fun i => fderiv ℝ v x (EuclideanSpace.single i 1))) v Ω := fun i =>
  LipschitzWith.hasWeakPartialDeriv_fderiv hv hΩ i

end Sobolev
