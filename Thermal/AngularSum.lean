/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularLaw
public import Thermal.OuterGraph

@[expose] public section

/-!
# Pointwise summation of both families of degree tests
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Outer Thermal.Poisson Filter

variable {t : ℕ → ℂ} {s : ℝ}

/-- Frequency k+1 of the lower bound for the degree. -/
def earning (γ : ℝ) (B : Factor (p n t s)) (k : ℕ) (x : Fin n → Circle) :=
  γ * collective (radialMode t s k) k x +
    (1 - γ) * ∑ i, gain (ratioTerm B (x i) k)

private theorem collective_sum
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (x : Fin n → Circle) :
    HasSum (fun k => collective (radialMode t s k) k x)
      (2 * (∑ i, -V' t s (x i)) - ∑' k, ‖radialMode t s k‖ ^ 2) := by
  have hw : Summable fun k => ‖radialMode t s k‖ := by simpa using radial_summable ht hs 0
  have h (z : Circle) :
      HasSum (fun k : ℕ => (radialMode t s k * (z : ℂ)^(k+1)).re) (-V' t s z) := by
    rw [V', neg_neg]
    refine (Summable.of_norm_bounded hw fun k => ?_).hasSum
    simpa [norm_pow, Circle.norm_coe] using
      Complex.abs_re_le_norm (radialMode t s k * (z : ℂ)^(k+1))
  have hd := hasSum_sum (s := Finset.univ)
    (f := fun i k => (radialMode t s k * (x i : ℂ)^(k+1)).re)
    (a := fun i => -V' t s (x i)) (fun i _ => h (x i))
  exact (hd.mul_left 2).sub (summable_radialMode ht hs).hasSum

/-- The total test improvement over the Euler slope is minus half the
pointwise score, with the differentiated Fourier penalty subtracted. -/
theorem earning_sum (γ : ℝ) (hn : 0 < n) (hs : 0 < s)
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (B : Factor (p n t s)) (x : Fin n → Circle) :
    HasSum (fun k => earning γ B k x)
      ((slope γ B x).re + (-score γ (V' t) (p n t) (p' n t) s x / 2 -
        γ * ∑' k, ‖radialMode t s k‖ ^ 2)) := by
  have h := hasSum_sum (s := Finset.univ)
    (f := fun i k => gain (ratioTerm B (x i) k))
    (a := fun i => (B.a.euler (x i)).re - p' n t s (x i) / p n t s (x i) / 2)
    (fun i _ => marginal_sum hn hs ht B (x i))
  have a := ((collective_sum ht hs x).mul_left γ).add (h.mul_left (1 - γ))
  refine a.summable.hasSum_iff.mpr (a.tsum_eq.trans ?_)
  rw [slope_re γ ht hs, score]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.sum_div]
  ring

private theorem collective_bound (w : ℂ) (k : ℕ) (x : Fin n → Circle) :
    ‖collective w k x‖ ≤ 2 * (n * ‖w‖) + ‖w‖ ^ 2 := by
  unfold collective
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Real.norm_of_nonneg (sq_nonneg _)]
  refine add_le_add_left ?_ _
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
  have h (i : Fin n) : ‖(w * (x i : ℂ) ^ (k+1)).re‖ ≤ ‖w‖ := by
    simpa [norm_pow, Circle.norm_coe] using Complex.abs_re_le_norm (w * (x i : ℂ) ^ (k+1))
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

theorem earning_bound (γ : ℝ) (hs : 0 < s)
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (B : Factor (p n t s)) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ k x, ‖earning γ B k x‖ ≤ b k := by
  obtain ⟨a, ha, he⟩ := gain_bound B
  have hw : Summable fun k => ‖radialMode t s k‖ := by simpa using radial_summable ht hs 0
  have h := (((hw.mul_left (n : ℝ)).mul_left 2).add
    (summable_radialMode ht hs)).mul_left ‖γ‖
  refine ⟨_, h.add ((ha.mul_left (n : ℝ)).mul_left ‖1 - γ‖), fun k x => ?_⟩
  unfold earning
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (collective_bound _ _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _))
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => he k (x i)


end Thermal.Angle
