/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularIntegral

@[expose] public section

/-!
# Symmetry of angular operators for the circular ensemble
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Polynomial Thermal.Weighted

private theorem angular_expand (γ : ℝ) (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    angular (γ : ℂ) i p =
      euler i p + γ • ∑ j ∈ Finset.univ.erase i, reflect i j p := by
  rw [angular_apply, mul_add, ← IsScalarTower.algebraMap_smul ℂ γ, mul_smul_comm,
    Finset.mul_sum]
  rfl

private theorem pairing_expand (ν : Measure Circle) [IsFiniteMeasure ν] {γ : ℝ} (hγ : 0 ≤ γ)
    (i : Fin n) (p q : MvPolynomial (Fin n) ℂ) :
    pairing ν γ (angular (γ : ℂ) i p) q =
      pairing ν γ (euler i p) q +
        (γ : ℂ) * ∑ j ∈ Finset.univ.erase i, pairing ν γ (reflect i j p) q := by
  let L : MvPolynomial (Fin n) ℂ →+ ℂ :=
    { toFun := fun r => pairing ν γ r q
      map_zero' := by simp [pairing]
      map_add' := fun _ _ => pairing_add_left ν hγ _ _ _ }
  rw [angular_expand, pairing_add_left ν hγ, pairing_smul_left]
  exact congrArg (fun z => pairing ν γ (euler i p) q + (γ : ℂ) * z)
    (map_sum L (fun j => reflect i j p) (Finset.univ.erase i))

private theorem moment_skew (ν : Measure Circle) [IsFiniteMeasure ν] {γ : ℝ} (hγ : 0 ≤ γ)
    (A : Module.End ℂ (MvPolynomial (Fin n) ℂ)) (p q : MvPolynomial (Fin n) ℂ) :
    moment ν γ (skew A p q) = pairing ν γ p (A q) - pairing ν γ (A p) q := by
  unfold moment skew bracket val
  simp_rw [mul_sub, ← mul_assoc]
  exact integral_sub (pairing_integrable ν hγ p (A q)) (pairing_integrable ν hγ (A p) q)

/-- Angular symmetry in the actual weighted torus integral. Neither a regularized
weight nor any adjoint or domain hypothesis occurs in the conclusion. -/
theorem angular_adjoint (ν : Measure Circle) [ν.IsHaarMeasure] {γ : ℝ} (hγ : 0 < γ)
    (i : Fin n) (p q : MvPolynomial (Fin n) ℂ) :
    pairing ν γ (angular (γ : ℂ) i p) q = pairing ν γ p (angular (γ : ℂ) i q) := by
  have h := moment_balance i p q ν hγ
  simp_rw [moment_skew ν hγ.le] at h
  rw [Finset.sum_sub_distrib, mul_sub, ← add_sub_add_comm] at h
  rw [pairing_expand ν hγ.le, ← pairing_conj ν γ p, pairing_expand ν hγ.le,
    map_add, map_mul, Complex.conj_ofReal, map_sum]
  simp_rw [pairing_conj]
  exact (sub_eq_zero.mp h).symm

end Thermal.Angle
