/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualRationalBasis
public import Thermal.EqualRationalDet

@[expose] public section

/-!
# Norm of the coefficient determinant
-/

noncomputable section

namespace Thermal.Rational

open Mobius
open scoped ComplexConjugate

variable {n : ℕ}

private theorem symmetry (a b : ℂ) : ‖1 - a * conj b‖ = ‖1 - b * conj a‖ := by
  rw [← Complex.norm_conj (1 - a * conj b), map_sub, map_one, map_mul, starRingEnd_self_apply,
    mul_comm]

private theorem diagonal (a : ℂ) (ha : ‖a‖ ≤ 1) : ‖1 - a * conj a‖ = 1 - ‖a‖^2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ha))]

theorem factor_norm (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖factor a‖^2 * (∏ i, (1 - ‖a i‖^2)) = ∏ i, ∏ j, ‖1 - a i * conj (a j)‖ := by
  induction n with
  | zero => simp [factor, Matrix.det_fin_zero]
  | succ n ih =>
    have h := ih (Fin.tail a) (fun k => ha k.succ)
    simp only [Fin.tail] at h
    rw [factor_succ, norm_mul, norm_prod]
    simp only [Fin.prod_univ_succ, diagonal _ (ha 0)]
    rw [Finset.prod_mul_distrib, ← h]
    simp_rw [symmetry (a 0)]
    ring

theorem product_ne_zero (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    (∏ i, ∏ j, ‖1 - a i * conj (a j)‖) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  exact norm_ne_zero_iff.mpr (denominator (ha i) (by rw [Complex.norm_conj]; exact (ha j).le))

end Thermal.Rational
