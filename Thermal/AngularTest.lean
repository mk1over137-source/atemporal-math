/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.GradedWeighted

@[expose] public section

/-!
# Degree bound from arbitrary polynomial tests at finitely many frequencies
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Weighted
open scoped InnerProductSpace

variable (ν : Measure Circle) [ν.IsHaarMeasure] {γ : ℝ}

private theorem backward_pow (hγ : 0 ≤ γ) (i : Fin n) (k : ℕ)
    (p q : MvPolynomial (Fin n) ℂ) :
    (pairing ν γ ((backward ν hγ i ^ k) p) q).re = (pairing ν γ p (X i ^ k * q)).re := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, ← backward_adj, pow_succ', mul_assoc]

private theorem tangent (hγ : 0 ≤ γ) (p q : MvPolynomial (Fin n) ℂ) :
    2 * (pairing ν γ p q).re - (pairing ν γ q q).re ≤ (pairing ν γ p p).re := by
  let cd := core ν hγ n
  let := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  let := InnerProductSpace.ofCore cd.toCore
  change 2 * ⟪p, q⟫_ℝ - ⟪q, q⟫_ℝ ≤ ⟪p, p⟫_ℝ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith only [norm_sub_sq_real p q, sq_nonneg ‖p - q‖]

private theorem pairing_sum (hγ : 0 ≤ γ) (p : Fin n → MvPolynomial (Fin n) ℂ)
    (q : MvPolynomial (Fin n) ℂ) :
    (pairing ν γ (∑ i, p i) q).re = ∑ i, (pairing ν γ (p i) q).re := by
  let cd := core ν hγ n
  let := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  let := InnerProductSpace.ofCore cd.toCore
  exact sum_inner (𝕜 := ℝ) _ p q

/-- At frequency k+1, test the collective adjoint against u and each
individual adjoint against v. Only forward powers occur in the formula. -/
def test (γ : ℝ) (p u : MvPolynomial (Fin n) ℂ) (v : Fin n → MvPolynomial (Fin n) ℂ)
    (k : ℕ) : ℝ :=
  γ * (2 * (∑ i, (pairing ν γ p (X i ^ (k+1) * u)).re) - (pairing ν γ u u).re) +
    (1 - γ) * ∑ i, (2 * (pairing ν γ p (X i ^ (k+1) * v i)).re - (pairing ν γ (v i) (v i)).re)

private def powerEnergy (hγ : 0 ≤ γ) (p : MvPolynomial (Fin n) ℂ) (k : ℕ) : ℝ :=
  let b := fun i => (backward ν hγ i ^ (k+1)) p
  γ * (pairing ν γ (∑ i, b i) (∑ i, b i)).re +
    (1 - γ) * ∑ i, (pairing ν γ (b i) (b i)).re

private theorem test_le (hγ : 0 ≤ γ) (hg : γ ≤ 1) (p u : MvPolynomial (Fin n) ℂ)
    (v : Fin n → MvPolynomial (Fin n) ℂ) (k : ℕ) :
    test ν γ p u v k ≤ powerEnergy ν hγ p k := by
  apply add_le_add (mul_le_mul_of_nonneg_left _ hγ)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sub_nonneg.mpr hg))
  · have ht := tangent ν hγ (∑ i, (backward ν hγ i ^ (k + 1)) p) u
    rw [pairing_sum ν hγ] at ht
    simp_rw [backward_pow] at ht
    exact ht
  · rw [← backward_pow ν hγ]
    exact tangent ν hγ _ _

private theorem powerEnergy_zero (hγ : 0 ≤ γ) (p : MvPolynomial (Fin n) ℂ)
    {k : ℕ} (hk : p.totalDegree ≤ k) : powerEnergy ν hγ p k = 0 := by
  have h (i : Fin n) : (backward ν hγ i ^ (k + 1)) p = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ hk)
    simp only [Nat.succ_eq_add_one] at hr
    rw [hr, add_comm, pow_add, mul_apply_eq_comp, backward_cutoff, map_zero]
  simp [powerEnergy, h, pairing]

/-- The test cutoff does not have to be bounded by the degree of p. -/
theorem test_bound (hγ : 0 < γ) (hg : γ ≤ 1) (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ i j, rename (Equiv.swap i j) p = p) (d : ℕ)
    (u : ℕ → MvPolynomial (Fin n) ℂ) (v : ℕ → Fin n → MvPolynomial (Fin n) ℂ) :
    ∑ k ∈ Finset.range d, test ν γ p (u k) (v k) k ≤
      (pairing ν γ p (∑ i, X i * pderiv i p)).re := by
  rw [polynomial_degree ν hγ p hp]
  have he (k : ℕ) : 0 ≤ powerEnergy ν hγ.le p k :=
    add_nonneg (mul_nonneg hγ.le (pairing_nonneg _ _ _))
      (mul_nonneg (sub_nonneg.mpr hg) (Finset.sum_nonneg fun _ _ => pairing_nonneg _ _ _))
  have eq : ∑ k ∈ Finset.range p.totalDegree, powerEnergy ν hγ.le p k =
      ∑ k ∈ Finset.range (max d p.totalDegree), powerEnergy ν hγ.le p k :=
    Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      (fun k _ hk => powerEnergy_zero ν hγ.le p (not_lt.mp (mt Finset.mem_range.mpr hk)))
  refine (Finset.sum_le_sum (s := Finset.range d)
    (fun k _ => test_le ν hγ.le hg p (u k) (v k) k)).trans ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
    (fun k _ _ => he k)).trans_eq eq.symm

end Thermal.Angle
