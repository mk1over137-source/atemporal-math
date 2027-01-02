/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.WeightSwap
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# The polynomial domain for the angular operators

Use the product of a Haar measure on the circle, weighted by the positive
power of the absolute Vandermonde. The pairing is unnormalised. Vanishing
of the weight along collisions does not create a null space, since Haar
measure is diffuse and finite grids in the torus detect polynomials.
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate InnerProductSpace Topology

noncomputable section

namespace Thermal.Weighted

variable {n : ℕ}

/-- Nontriviality together with connectedness makes Haar measure diffuse. -/
private theorem circle_nontrivial : Nontrivial Circle := by
  refine ⟨1, -1, fun h => ?_⟩
  have eq := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_neg, Circle.coe_one] at eq
  norm_num at eq

theorem haar_nullSingleton (ν : Measure Circle) [ν.IsHaarMeasure] : NullSingletonClass ν := by
  let := circle_nontrivial
  infer_instance

private theorem infinite_values : (Set.range fun z : Circle => (z : ℂ)).Infinite := by
  let := circle_nontrivial
  let : Infinite Circle := Set.infinite_univ_iff.mp (infinite_of_mem_nhds 1 Filter.univ_mem)
  exact Set.infinite_range_of_injective Circle.coe_injective

/-- The restriction of an analytic polynomial to the distinguished boundary
is faithful, by taking a sufficiently large finite grid on each circle. -/
theorem eq_zero_of_torus (p : MvPolynomial (Fin n) ℂ)
    (h : ∀ z : Fin n → Circle, eval (fun i => (z i : ℂ)) p = 0) : p = 0 := by
  choose S hs hc using fun i => infinite_values.exists_subset_card_eq (p.degreeOf i + 1)
  apply eq_zero_of_eval_zero_at_prod_finset p S (fun i => by rw [hc]; exact Nat.lt_succ_self _)
  intro x hx
  choose z hz using fun i => hs i (hx i)
  rw [← show (fun i => (z i : ℂ)) = x from funext hz]
  exact h z

/-- The complex pairing with the circular ensemble weight, linear in the second argument. -/
def pairing (ν : Measure Circle) (γ : ℝ) (p q : MvPolynomial (Fin n) ℂ) : ℂ :=
  ∫ z, ((chordProduct z ^ (2 * γ) : ℝ) : ℂ) * conj (eval (fun i => (z i : ℂ)) p) *
    eval (fun i => (z i : ℂ)) q ∂Measure.pi (fun _ : Fin n => ν)

theorem continuous_eval_torus (p : MvPolynomial (Fin n) ℂ) :
    Continuous fun z : Fin n → Circle => eval (fun i => (z i : ℂ)) p :=
  p.continuous_eval.comp (continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i))

theorem continuous_weight {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous fun z : Fin n → Circle => chordProduct z ^ (2 * γ) := by
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
  exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    (continuous_apply i).dist (continuous_apply j)

theorem pairing_integrable (ν : Measure Circle) [IsFiniteMeasure ν] {γ : ℝ} (hγ : 0 ≤ γ)
    (p q : MvPolynomial (Fin n) ℂ) :
    Integrable (fun z : Fin n → Circle => ((chordProduct z ^ (2 * γ) : ℝ) : ℂ) *
      conj (eval (fun i => (z i : ℂ)) p) * eval (fun i => (z i : ℂ)) q)
      (Measure.pi (fun _ : Fin n => ν)) := by
  have h := (Complex.continuous_ofReal.comp (continuous_weight (n := n) hγ)).mul
    (continuous_eval_torus p).conj
  exact (h.mul (continuous_eval_torus q)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem pairing_self (ν : Measure Circle) (γ : ℝ) (p : MvPolynomial (Fin n) ℂ) :
    (pairing ν γ p p).re = ∫ z, chordProduct z ^ (2 * γ) *
      ‖eval (fun i => (z i : ℂ)) p‖ ^ 2 ∂Measure.pi (fun _ : Fin n => ν) := by
  rw [← Complex.ofReal_re (∫ z, chordProduct z ^ (2 * γ) *
    ‖eval (fun i => (z i : ℂ)) p‖ ^ 2 ∂Measure.pi (fun _ : Fin n => ν)),
    ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_assoc, mul_comm (conj _)]

theorem pairing_nonneg (ν : Measure Circle) (γ : ℝ) (p : MvPolynomial (Fin n) ℂ) :
    0 ≤ (pairing ν γ p p).re := by
  rw [pairing_self]
  exact integral_nonneg (fun z => mul_nonneg (Real.rpow_nonneg (chordProduct_nonneg z) _)
    (sq_nonneg _))

theorem pairing_definite (ν : Measure Circle) [ν.IsHaarMeasure] {γ : ℝ} (hγ : 0 ≤ γ)
    (p : MvPolynomial (Fin n) ℂ) (h : (pairing ν γ p p).re = 0) : p = 0 := by
  let := haar_nullSingleton ν
  let f := fun z : Fin n → Circle => eval (fun i => (z i : ℂ)) p
  let μ := Measure.pi (fun _ : Fin n => ν)
  have hf : Continuous f := continuous_eval_torus p
  rw [pairing_self] at h
  have hzero : (fun z => chordProduct z ^ (2 * γ) * ‖f z‖ ^ 2) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun z =>
      mul_nonneg (Real.rpow_nonneg (chordProduct_nonneg z) _) (sq_nonneg _)) ?_).mp h
    exact ((continuous_weight hγ).mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : f =ᵐ[μ] 0 := by
    filter_upwards [hzero, distinct_ae (n := n) ν] with z hz hd
    have hpos := Real.rpow_pos_of_pos (chordProduct_pos hd) (2 * γ)
    have hsq : ‖f z‖ ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hpos.ne'
    simpa using hsq
  exact eq_zero_of_torus p (congrFun (Measure.eq_of_ae_eq he hf continuous_zero))

theorem pairing_conj (ν : Measure Circle) (γ : ℝ) (p q : MvPolynomial (Fin n) ℂ) :
    conj (pairing ν γ q p) = pairing ν γ p q := by
  unfold pairing
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [map_mul, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
  ring

theorem pairing_add_left (ν : Measure Circle) [IsFiniteMeasure ν] {γ : ℝ} (hγ : 0 ≤ γ)
    (p q r : MvPolynomial (Fin n) ℂ) :
    pairing ν γ (p + q) r = pairing ν γ p r + pairing ν γ q r := by
  unfold pairing
  simp_rw [map_add, mul_add, add_mul]
  exact integral_add (pairing_integrable ν hγ p r) (pairing_integrable ν hγ q r)

theorem pairing_smul_left (ν : Measure Circle) (γ : ℝ) (p q : MvPolynomial (Fin n) ℂ)
    (r : ℝ) : pairing ν γ (r • p) q = (r : ℂ) * pairing ν γ p q := by
  unfold pairing
  rw [← integral_const_mul, ← IsScalarTower.algebraMap_smul ℂ r p, smul_eq_C_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [map_mul, eval_C, map_mul, show algebraMap ℝ ℂ r = (r : ℂ) from rfl, Complex.conj_ofReal]
  ring

/-- The real part of the weighted sesquilinear form defines the inner product
on the original polynomial module, without a null-space quotient. -/
abbrev core (ν : Measure Circle) [ν.IsHaarMeasure] {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    InnerProductSpace.Core ℝ (MvPolynomial (Fin n) ℂ) where
  inner p q := (pairing ν γ p q).re
  conj_inner_symm p q := by
    change (pairing ν γ q p).re = (pairing ν γ p q).re
    rw [← pairing_conj ν γ p q, Complex.conj_re]
  re_inner_nonneg := pairing_nonneg ν γ
  add_left p q r := by
    change (pairing ν γ (p + q) r).re = _
    rw [pairing_add_left ν hγ, Complex.add_re]
  smul_left p q r := by
    change (pairing ν γ (r • p) q).re = _
    rw [pairing_smul_left, Complex.re_ofReal_mul]
    rfl
  definite := pairing_definite ν hγ

theorem pairing_X (ν : Measure Circle) (γ : ℝ) (i : Fin n)
    (p q : MvPolynomial (Fin n) ℂ) :
    pairing ν γ (X i * p) (X i * q) = pairing ν γ p q := by
  unfold pairing
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  simp only [map_mul, eval_X]
  have hc : (z i : ℂ) * conj (z i : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, Complex.ofReal_one]
  conv_rhs => rw [← one_mul (_ * _ * _), ← hc]
  ring

theorem pairing_swap (ν : Measure Circle) [IsFiniteMeasure ν] (γ : ℝ) (i j : Fin n)
    (p q : MvPolynomial (Fin n) ℂ) :
    pairing ν γ (rename (Equiv.swap i j) p) q = pairing ν γ p (rename (Equiv.swap i j) q) := by
  unfold pairing
  rw [← Angle.integral_perm ν (Equiv.swap i j)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Angle.chordProduct_perm, eval_rename, eval_rename]
  have he : ((fun l => ((z ∘ Equiv.swap i j) l : ℂ)) ∘ Equiv.swap i j) =
      (fun l => (z l : ℂ)) := by funext l; simp
  rw [he]
  rfl

theorem chordProduct_rotate (u : Circle) (z : Fin n → Circle) :
    chordProduct ((fun _ => u) * z) = chordProduct z := by
  unfold chordProduct
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  change dist ((↑(u * z i)) : ℂ) (↑(u * z j)) = dist (z i : ℂ) (z j : ℂ)
  rw [Complex.dist_eq, Complex.dist_eq, Circle.coe_mul, Circle.coe_mul,
    ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

private theorem eval_rotate {p : MvPolynomial (Fin n) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (u : Circle) (z : Fin n → Circle) :
    eval (fun i => (((fun _ : Fin n => u) * z) i : ℂ)) p =
      (u : ℂ) ^ d * eval (fun i => (z i : ℂ)) p := by
  rw [← hp.eval_smul]
  rfl

theorem pairing_rotate (ν : Measure Circle) [ν.IsHaarMeasure] (γ : ℝ)
    {p q : MvPolynomial (Fin n) ℂ} {d e : ℕ} (hp : p.IsHomogeneous d)
    (hq : q.IsHomogeneous e) (u : Circle) :
    (u : ℂ) ^ d * pairing ν γ p q = (u : ℂ) ^ e * pairing ν γ p q := by
  unfold pairing
  conv_lhs => rw [← integral_mul_left_eq_self _ (fun _ => u)]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [chordProduct_rotate, eval_rotate hp, eval_rotate hq, map_mul]
  have hc : (u : ℂ) ^ d * conj ((u : ℂ) ^ d) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, Circle.norm_coe,
      one_pow, one_pow, Complex.ofReal_one]
  conv_rhs => rw [← one_mul (_ * (_ * _ * _)), ← hc]
  ring

/-- Simultaneous rotation separates any two distinct total degrees. -/
theorem pairing_orthogonal (ν : Measure Circle) [ν.IsHaarMeasure] (γ : ℝ)
    {p q : MvPolynomial (Fin n) ℂ} {d e : ℕ} (hp : p.IsHomogeneous d)
    (hq : q.IsHomogeneous e) (hne : d ≠ e) : pairing ν γ p q = 0 := by
  by_contra h
  have hpoly : (_root_.Polynomial.X : _root_.Polynomial ℂ) ^ d =
      _root_.Polynomial.X ^ e := by
    apply _root_.Polynomial.eq_of_infinite_eval_eq
    refine infinite_values.mono ?_
    rintro _ ⟨u, rfl⟩
    simpa using mul_right_cancel₀ h (pairing_rotate ν γ hp hq u)
  exact hne (by simpa using congrArg _root_.Polynomial.natDegree hpoly)

end Thermal.Weighted
