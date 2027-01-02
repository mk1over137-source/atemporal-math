/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.DysonEndpoint
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# Good's asymmetric Dyson recurrence on the torus

For an active index set, lower one positive exponent by Lagrange interpolation.
A zero exponent permits deleting that variable after averaging a polynomial
over its coordinate rotation. The product measure always has the same number
of coordinates, even when the active set shrinks.
-/

open MeasureTheory Finset
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Dyson

variable {n : ℕ}

/-- Factors in one row of Good's product. -/
def row (s : Finset (Fin n)) (i : Fin n) (z : Fin n → Circle) : ℂ :=
  ∏ j ∈ s.erase i, (1 - (z i : ℂ) / z j)

/-- Integer exponents can be different in each row. -/
def good (s : Finset (Fin n)) (a : Fin n → ℕ) (z : Fin n → Circle) : ℂ :=
  ∏ i ∈ s, row s i z ^ a i

theorem good_continuous (s : Finset (Fin n)) (a : Fin n → ℕ) : Continuous (good s a) := by
  have hc (i : Fin n) : Continuous fun z : Fin n → Circle => (z i : ℂ) :=
    continuous_subtypeVal.comp (continuous_apply i)
  exact continuous_finsetProd _ fun i _ => (continuous_finsetProd _ fun j _ =>
    continuous_const.sub ((hc i).div (hc j) fun z => Circle.coe_ne_zero (z j))).pow _

private theorem row_ne_zero (s : Finset (Fin n)) (i : Fin n) {z : Fin n → Circle}
    (hz : Function.Injective z) : row s i z ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun he => ?_
  have h := (div_eq_one_iff_eq (Circle.coe_ne_zero (z j))).mp he.symm
  exact (mem_erase.mp hj).1 (hz (Circle.coe_injective h)).symm

theorem rows_inverse_sum {s : Finset (Fin n)} (hs : s.Nonempty) {z : Fin n → Circle}
    (hz : Function.Injective z) : ∑ i ∈ s, (row s i z)⁻¹ = 1 := by
  let v := fun i => (z i : ℂ)
  have hv : Function.Injective v := Circle.coe_injective.comp hz
  have h := congrArg (_root_.Polynomial.eval (0 : ℂ)) (Lagrange.sum_basis hv.injOn hs)
  rw [_root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_one] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  rw [row, ← prod_inv_distrib, Lagrange.basis, _root_.Polynomial.eval_prod]
  refine prod_congr rfl fun j hj => ?_
  have hn := Circle.coe_ne_zero (z j)
  have hne : (z i : ℂ) ≠ z j := hv.ne (mem_erase.mp hj).1.symm
  simp only [Lagrange.basisDivisor, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
    _root_.Polynomial.eval_sub, _root_.Polynomial.eval_X, v]
  rw [one_sub_div hn, inv_div, zero_sub, ← neg_sub (z j : ℂ), inv_neg]
  ring

/-- Lower one of the active exponents. -/
def lower (a : Fin n → ℕ) (i : Fin n) : Fin n → ℕ := Function.update a i (a i - 1)

private theorem lower_same {s : Finset (Fin n)} (a : Fin n → ℕ) {i : Fin n}
    (hi : i ∈ s) (ha : 0 < a i) (z : Fin n → Circle) :
    good s (lower a i) z * row s i z = good s a z := by
  unfold good lower
  rw [← prod_erase_mul _ _ hi, ← prod_erase_mul s (fun j => row s j z ^ a j) hi,
    mul_assoc, Function.update_self, ← pow_succ, Nat.sub_add_cancel ha]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem good_lower {s : Finset (Fin n)} (hs : s.Nonempty) {a : Fin n → ℕ}
    (ha : ∀ i ∈ s, 0 < a i) {z : Fin n → Circle} (hz : Function.Injective z) :
    good s a z = ∑ i ∈ s, good s (lower a i) z := by
  calc
    good s a z = good s a z * ∑ i ∈ s, (row s i z)⁻¹ := by rw [rows_inverse_sum hs hz, mul_one]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [← lower_same a hi (ha i hi), mul_inv_cancel_right₀ (row_ne_zero s i hz)]

private theorem eval_average (ν : Measure Circle) [ν.IsHaarMeasure] (p : _root_.Polynomial ℂ) :
    (∫ u : Circle, p.eval (u : ℂ) ∂ν) = ν.real Set.univ • p.eval 0 := by
  have hi (q : _root_.Polynomial ℂ) : Integrable (fun u : Circle => q.eval (u : ℂ)) ν :=
    (show Continuous (fun u : Circle => q.eval (u : ℂ)) from
      q.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [_root_.Polynomial.eval_add, integral_add (hi p) (hi q), hp, hq, smul_add]
  | monomial d a =>
    simp_rw [_root_.Polynomial.eval_monomial]
    rw [integral_const_mul]
    cases d with
    | zero => simp [Complex.real_smul, mul_comm]
    | succ d =>
      have hz : (∫ u : Circle, (u : ℂ) ^ (d + 1) ∂ν) = 0 := by
        simpa using mixed_moment ν 0 (d + 1)
      simp [hz]

/-- Rotation by the inverse of the variable of integration makes the
boundary dependence an ordinary analytic polynomial. -/
private def boundaryPoly (s : Finset (Fin n)) (a : Fin n → ℕ) (k : Fin n)
    (z : Fin n → Circle) : _root_.Polynomial ℂ :=
  ∏ i ∈ s.erase k, (1 - _root_.Polynomial.C ((z i : ℂ) / z k) * _root_.Polynomial.X) ^ a i

private theorem row_boundary {s : Finset (Fin n)} {k : Fin n} (hk : k ∈ s) {i : Fin n}
    (hi : i ≠ k) (z : Fin n → Circle) (u : Circle) :
    row s i (Pi.mulSingle k u⁻¹ * z) =
      row (s.erase k) i z * (1 - (z i : ℂ) / z k * u) := by
  unfold row
  rw [← prod_erase_mul _ _ (mem_erase.mpr ⟨hi.symm, hk⟩), erase_right_comm]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    have hjk := (mem_erase.mp (mem_erase.mp hj).2).1
    simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne hjk, one_mul]
  · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_same, one_mul,
      Circle.coe_mul, Circle.coe_inv, div_eq_mul_inv, mul_inv, inv_inv]
    ring

private theorem good_boundary {s : Finset (Fin n)} {a : Fin n → ℕ} {k : Fin n}
    (hk : k ∈ s) (ha : a k = 0) (z : Fin n → Circle) (u : Circle) :
    good s a (Pi.mulSingle k u⁻¹ * z) =
      good (s.erase k) a z * (boundaryPoly s a k z).eval (u : ℂ) := by
  unfold good boundaryPoly
  rw [← prod_erase_mul _ _ hk, ha, pow_zero, mul_one, _root_.Polynomial.eval_prod,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [row_boundary hk (mem_erase.mp hi).1, mul_pow, _root_.Polynomial.eval_pow,
    _root_.Polynomial.eval_sub, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
    _root_.Polynomial.eval_X, _root_.Polynomial.eval_one]

theorem integral_delete (ν : Measure Circle) [ν.IsHaarMeasure] {s : Finset (Fin n)}
    {a : Fin n → ℕ} {k : Fin n} (hk : k ∈ s) (ha : a k = 0) :
    (∫ z, good s a z ∂Measure.pi (fun _ => ν)) =
      ∫ z, good (s.erase k) a z ∂Measure.pi (fun _ => ν) := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let F := fun (u : Circle) (z : Fin n → Circle) => good s a (Pi.mulSingle k u⁻¹ * z)
  have hc : Continuous (Function.uncurry F) :=
    (good_continuous s a).comp (((continuous_mulSingle (A := fun _ => Circle) k).comp continuous_fst.inv).mul
      continuous_snd)
  have hf : Integrable (Function.uncurry F) (ν.prod μ) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 (u : Circle) : (∫ z, F u z ∂μ) = ∫ z, good s a z ∂μ :=
    integral_mul_left_eq_self (good s a) (Pi.mulSingle k u⁻¹)
  have h2 (z : Fin n → Circle) :
      (∫ u, F u z ∂ν) = (ν.real Set.univ : ℂ) * good (s.erase k) a z := by
    have hp : (boundaryPoly s a k z).eval 0 = 1 := by
      simp [boundaryPoly, _root_.Polynomial.eval_prod]
    simp_rw [F, good_boundary hk ha]
    rw [integral_const_mul, eval_average ν, hp, Complex.real_smul, mul_one, mul_comm]
  have h := integral_integral_swap hf
  simp_rw [h1, h2] at h
  rw [integral_const, Complex.real_smul, integral_const_mul] at h
  have hm : 0 < ν.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos ν Set.univ_nonempty).ne'
      (measure_ne_top _ _)
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne') h

private theorem lower_sum (s : Finset (Fin n)) (a : Fin n → ℕ) {i : Fin n}
    (hi : i ∈ s) (ha : 0 < a i) :
    (∑ j ∈ s, lower a i j) + 1 = ∑ j ∈ s, a j := by
  rw [← sum_erase_add s (lower a i) hi, ← sum_erase_add s a hi, add_assoc]
  unfold lower
  rw [Function.update_self, Nat.sub_add_cancel ha]
  congr 1
  exact sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _

private theorem lower_prod (s : Finset (Fin n)) (a : Fin n → ℕ) {i : Fin n}
    (hi : i ∈ s) (ha : 0 < a i) :
    (∏ j ∈ s, (a j).factorial) = a i * ∏ j ∈ s, (lower a i j).factorial := by
  rw [← mul_prod_erase _ (fun j => (a j).factorial) hi,
    ← mul_prod_erase _ (fun j => (lower a i j).factorial) hi, ← mul_assoc]
  unfold lower
  rw [Function.update_self, show (a i).factorial = a i * (a i - 1).factorial from
    (congrArg Nat.factorial (Nat.sub_add_cancel ha)).symm.trans
      ((Nat.factorial_succ _).trans (congrArg (· * (a i - 1).factorial) (Nat.sub_add_cancel ha)))]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

private theorem integral_lower (ν : Measure Circle) [ν.IsHaarMeasure]
    {s : Finset (Fin n)} (hs : s.Nonempty) {a : Fin n → ℕ} (ha : ∀ i ∈ s, 0 < a i) :
    (∫ z, good s a z ∂Measure.pi (fun _ => ν)) =
      ∑ i ∈ s, ∫ z, good s (lower a i) z ∂Measure.pi (fun _ => ν) := by
  let _ := Weighted.haar_nullSingleton ν
  rw [← integral_finsetSum _ (fun i _ => (good_continuous s (lower a i)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae ((distinct_ae ν).mono fun _ hz => good_lower hs ha hz)

/-- The asymmetric Dyson integral. Multiplying through by all factorials
avoids division during the induction. -/
theorem good_integral (ν : Measure Circle) [ν.IsHaarMeasure]
    (s : Finset (Fin n)) (a : Fin n → ℕ) :
    (↑(∏ i ∈ s, (a i).factorial) : ℂ) * (∫ z, good s a z ∂Measure.pi (fun _ => ν)) =
      (↑(∑ i ∈ s, a i).factorial : ℂ) * (ν.real Set.univ : ℂ) ^ n := by
  by_cases hs : s.Nonempty
  · by_cases ha : ∀ i ∈ s, 0 < a i
    · rw [integral_lower ν hs ha, mul_sum]
      let m := ∑ i ∈ s, a i
      have hstep (i) (hi : i ∈ s) := good_integral ν s (lower a i)
      have hm : 0 < m := sum_pos ha hs
      have hfm : m.factorial = m * (m - 1).factorial := by
        have h := Nat.factorial_succ (m - 1)
        rw [Nat.sub_add_cancel hm] at h
        exact h
      calc
        _ = ∑ i ∈ s, (a i : ℂ) * ((↑(m - 1).factorial : ℂ) * (ν.real Set.univ : ℂ) ^ n) := by
          refine sum_congr rfl fun i hi => ?_
          have he : m - 1 = ∑ j ∈ s, lower a i j := by
            unfold m
            exact (Nat.sub_eq_of_eq_add (lower_sum s a hi (ha i hi)).symm)
          rw [lower_prod s a hi (ha i hi), Nat.cast_mul, mul_assoc, hstep i hi, he]
        _ = _ := by
          rw [← sum_mul, ← Nat.cast_sum, hfm, Nat.cast_mul, mul_assoc]
    · push Not at ha
      obtain ⟨i, hi, hzero⟩ := ha
      have he : a i = 0 := Nat.eq_zero_of_le_zero hzero
      have hs' : ∑ j ∈ s.erase i, a j = ∑ j ∈ s, a j := sum_erase s he
      have hp : (∏ j ∈ s.erase i, (a j).factorial) = ∏ j ∈ s, (a j).factorial :=
        prod_erase s (by rw [he, Nat.factorial_zero])
      rw [integral_delete ν hi he, ← hp, good_integral ν (s.erase i) a, hs']
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [good, Measure.real_def, Measure.pi_univ, ENNReal.toReal_pow, Complex.real_smul]
termination_by s.card + ∑ i ∈ s, a i
decreasing_by
  · have h := lower_sum s a hi (ha i hi)
    omega
  · rw [hs']
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hi) _

private theorem pair_identity (v w : Circle) :
    (1 - (v : ℂ) / w) * (1 - (w : ℂ) / v) = ((dist v w ^ 2 : ℝ) : ℂ) := by
  have hd : dist v w = ‖(v : ℂ) - w‖ := Complex.dist_eq _ _
  rw [hd, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub,
    ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, Circle.coe_inv, Circle.coe_inv]
  have hv := Circle.coe_ne_zero v
  have hw := Circle.coe_ne_zero w
  field_simp

private theorem prod_pairs (f : Fin n → Fin n → ℂ) :
    (∏ i, ∏ j ∈ univ.erase i, f i j) = ∏ i, ∏ j ∈ Ioi i, f i j * f j i := by
  have split (i : Fin n) :
      (∏ j ∈ univ.erase i, f i j) = (∏ j ∈ Ioi i, f i j) * ∏ j ∈ Iio i, f i j := by
    rw [← prod_filter_mul_prod_filter_not _ (i < ·)]
    have hgt : (univ.erase i).filter (i < ·) = Ioi i := by
      ext j
      simp
      omega
    have hlt : (univ.erase i).filter (fun j => ¬i < j) = Iio i := by
      ext j
      simp
      omega
    rw [hgt, hlt]
  have reverse :
      (∏ i, ∏ j ∈ Iio i, f i j) = ∏ i, ∏ j ∈ Ioi i, f j i := by
    have he (i : Fin n) : Iio i = univ.filter (· < i) := by ext; simp
    have he' (i : Fin n) : Ioi i = univ.filter (i < ·) := by ext; simp
    simp_rw [he, he', prod_filter]
    exact prod_comm
  simp_rw [split, prod_mul_distrib]
  rw [reverse]

theorem good_uniform (z : Fin n → Circle) (k : ℕ) :
    good univ (fun _ => k) z = ((chordProduct z ^ (2 * k) : ℝ) : ℂ) := by
  unfold good row chordProduct
  rw [prod_pow, prod_pairs (fun i j => 1 - (z i : ℂ) / z j), pow_mul]
  simp_rw [pair_identity, Complex.ofReal_pow, Complex.ofReal_prod, prod_pow]

/-- Dyson's integral at every nonnegative integer parameter. -/
theorem integer_integral (ν : Measure Circle) [ν.IsHaarMeasure] (n k : ℕ) :
    (k.factorial : ℝ) ^ n * (∫ z, chordProduct z ^ (2 * k) ∂Measure.pi (fun _ : Fin n => ν)) =
      ((n * k).factorial : ℝ) * ν.real Set.univ ^ n := by
  have h := good_integral ν (univ : Finset (Fin n)) (fun _ => k)
  simp_rw [good_uniform, integral_complex_ofReal, prod_const, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  apply Complex.ofReal_injective
  push_cast
  simpa using h

end Thermal.Dyson
