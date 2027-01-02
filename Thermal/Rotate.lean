/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Rotating one particle in the regularized circular weight

The two endpoints of a pair give the same formula when the moving particle
is placed first. A positive shift of each squared chord makes this calculation
valid even at collisions.
-/

open scoped ComplexConjugate InnerProductSpace
open Complex (I)
open Finset

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

private theorem velocity (z w : Circle) :
    ((2 * ⟪(z : ℂ) - w, I * z⟫_ℝ : ℝ) : ℂ) =
      I * (conj ((z : ℂ) - w) * ((z : ℂ) + w)) := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  change ((2 * (I * z * conj ((z : ℂ) - w)).re : ℝ) : ℂ) = _
  rw [← Complex.add_conj, map_mul, map_mul, Complex.conj_I, starRingEnd_self_apply, map_sub]
  have h : (z : ℂ) * conj (z : ℂ) = (w : ℂ) * conj (w : ℂ) := by simp [Complex.mul_conj]
  linear_combination -I * h

private theorem moving_pair (γ : ℝ) {ε : ℝ} (he : 0 < ε) (z w : Circle) :
    HasDerivAt (fun t : ℝ => (((dist (Circle.exp t * z) w ^ 2 + ε) ^ γ : ℝ) : ℂ))
      ((((dist z w ^ 2 + ε) ^ γ : ℝ) : ℂ) * (I * γ * drift ε z w)) 0 := by
  have hz : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) I 0 := by
    simpa using (((hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const I).cexp.comp_ofReal)
  have hd := (((hz.mul_const (z : ℂ)).sub_const (w : ℂ)).norm_sq).add_const ε
  have h : 0 < dist z w ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) he
  simp only [Circle.exp_zero, Circle.coe_one, one_mul] at hd
  have eq (a b : Circle) : ‖(a : ℂ) - b‖ = dist a b := (dist_eq_norm _ _).symm
  simp only [← Circle.coe_mul, eq] at hd
  refine ((hd.rpow_const (p := γ) (Or.inl (by simpa using h.ne'))).ofReal_comp).congr_deriv ?_
  rw [Circle.exp_zero, one_mul, Complex.ofReal_mul, Complex.ofReal_mul, velocity,
    Real.rpow_sub_one h.ne', Complex.ofReal_div, drift]
  ring

private theorem prod_rate {α : Type*} (s : Finset α)
    (f : α → ℝ → ℂ) (d : α → ℂ) (hf : ∀ j ∈ s, HasDerivAt (f j) (f j 0 * d j) 0) :
    HasDerivAt (fun t => ∏ j ∈ s, f j t) ((∏ j ∈ s, f j 0) * ∑ j ∈ s, d j) 0 := by
  classical
  refine (HasDerivAt.fun_finsetProd hf).congr_deriv ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [smul_eq_mul, ← mul_assoc, prod_erase_mul _ _ hj]

private theorem pair_rate (γ : ℝ) {ε : ℝ} (he : 0 < ε)
    (x : Fin n → Circle) (i j k : Fin n) :
    HasDerivAt (fun t =>
      (((dist (rot i t x j) (rot i t x k) ^ 2 + ε) ^ γ : ℝ) : ℂ))
      ((((dist (x j) (x k) ^ 2 + ε) ^ γ : ℝ) : ℂ) *
        ((if j = i then I * γ * drift ε (x i) (x k) else 0) +
         (if k = i then I * γ * drift ε (x i) (x j) else 0))) 0 := by
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp [drift, hasDerivAt_const]
    simpa [rot, hk] using moving_pair γ he (x i) (x k)
  by_cases hk : k = i
  · subst k
    simpa [rot, hj, dist_comm (x j)] using moving_pair γ he (x i) (x j)
  simp [rot, hj, hk, hasDerivAt_const]

private theorem sum_pairs (i : Fin n) (d : Fin n → ℂ) :
    (∑ j, ∑ k ∈ Ioi j, ((if j = i then d k else 0) + (if k = i then d j else 0))) =
      ∑ k ∈ univ.erase i, d k := by
  have hl (j : Fin n) :
      (∑ k ∈ Ioi j, if j = i then d k else 0) = if j = i then ∑ k ∈ Ioi j, d k else 0 := by
    split <;> simp_all
  have hr : (univ.filter fun j => j < i) = Iio i := by ext; simp
  have hs : univ.erase i = ({i} : Finset (Fin n))ᶜ := by ext; simp
  simp only [sum_add_distrib, hl, sum_ite_eq', mem_Ioi, mem_univ, ite_true]
  rw [← sum_filter, hr, hs, ← Ioi_disjUnion_Iio, sum_disjUnion]

/-- The derivative of the entire regularized weight after rotating a single
coordinate. No distinctness or positivity of the exponent is needed. -/
theorem smoothWeight_deriv (γ : ℝ) {ε : ℝ} (he : 0 < ε) (i : Fin n) (x : Fin n → Circle) :
    HasDerivAt (fun t => (smoothWeight γ ε (rot i t x) : ℂ))
      (I * γ * (smoothWeight γ ε x : ℂ) *
        ∑ j ∈ univ.erase i, drift ε (x i) (x j)) 0 := by
  let f (j k : Fin n) (t : ℝ) :=
    (((dist (rot i t x j) (rot i t x k) ^ 2 + ε) ^ γ : ℝ) : ℂ)
  let d (k : Fin n) := I * γ * drift ε (x i) (x k)
  let a (j k : Fin n) := (if j = i then d k else 0) + (if k = i then d j else 0)
  have hrot : rot i 0 x = x := by simp [rot]
  have h (j k : Fin n) (_ : k ∈ Ioi j) :
      HasDerivAt (f j k) (f j k 0 * a j k) 0 := by
    simpa only [f, a, d, hrot] using pair_rate γ he x i j k
  have hp := prod_rate univ (fun j t => ∏ k ∈ Ioi j, f j k t)
    (fun j => ∑ k ∈ Ioi j, a j k) (fun j _ => prod_rate (Ioi j) (f j) (a j) (h j))
  simp only [smoothWeight, Complex.ofReal_prod]
  refine hp.congr_deriv ?_
  rw [show (∑ j, ∑ k ∈ Ioi j, a j k) = _ from sum_pairs i d]
  simp only [d, ← mul_sum, f, hrot]
  ring

end Thermal.Angle
