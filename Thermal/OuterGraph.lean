/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularBoundary
public import Thermal.OuterFactor
public import Thermal.PoissonFields
public import Thermal.FlowPartition
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

/-!
# Symmetric fields of one-sided series

Lifting the power sum polynomial at each frequency controls both the
series and its Euler derivative in the uniform norm. Taking limits in
this graph works for either indexing convention for the constant mode.
-/

open Filter MvPolynomial
open scoped Topology
noncomputable section
namespace Thermal.Angle

variable {n : ℕ}

private def tracePoly (n d : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i, X i ^ d

private theorem trace_sym (n d : ℕ) : Sym (tracePoly n d) := by
  intro i j
  simp only [tracePoly, map_sum, map_pow, rename_X]
  exact Equiv.sum_comp (Equiv.swap i j) fun k => X k ^ d

private theorem trace_total (n d : ℕ) :
    totalMap (tracePoly n d) = (d : ℂ) • tracePoly n d := by
  have h : (tracePoly n d).IsHomogeneous d :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i _
  rw [← total_eq, Nat.cast_smul_eq_nsmul]
  exact h.sum_X_mul_pderiv

private theorem trace_apply (d : ℕ) (x : Fin n → Circle) :
    ev (tracePoly n d) x = ∑ i, (x i : ℂ) ^ d := by
  change val _ _ = _
  simp [tracePoly, val]

private theorem trace_bound (n d : ℕ) : ‖ev (tracePoly n d)‖ ≤ (n : ℝ) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [trace_apply]
  exact (norm_sum_le _ _).trans (by simp)

private theorem trace_summable (n : ℕ) (d : ℕ → ℕ) {a : ℕ → ℂ}
    (ha : Summable fun k => ‖a k‖) :
    Summable fun k => a k • ev (tracePoly n (d k)) := by
  apply Summable.of_norm_bounded (ha.mul_right (n : ℝ))
  intro k
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (trace_bound _ _) (norm_nonneg _)

private theorem circle_summable (d : ℕ → ℕ) {a : ℕ → ℂ} (ha : Summable fun k => ‖a k‖)
    (z : Circle) : Summable fun k => a k * (z : ℂ) ^ d k := by
  apply Summable.of_norm
  simpa using ha

private theorem trace_sum (d : ℕ → ℕ) {a : ℕ → ℂ} (ha : Summable fun k => ‖a k‖)
    (x : Fin n → Circle) :
    (∑' k, a k • ev (tracePoly n (d k))) x = ∑ i, ∑' k, a k * (x i : ℂ) ^ d k := by
  rw [tsum_apply (trace_summable n d ha)]
  simp only [smul_apply, trace_apply, smul_eq_mul, Finset.mul_sum]
  exact Summable.tsum_finsetSum (f := fun i k => a k * (x i : ℂ) ^ d k)
    fun i _ => circle_summable d ha (x i)

private theorem graph_sum (d : ℕ → ℕ) {a b : ℕ → ℂ}
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    (he : ∀ k, (d k : ℂ) * a k = b k) :
    Graph (∑' k, a k • ev (tracePoly n (d k))) (∑' k, b k • ev (tracePoly n (d k))) := by
  refine graph_limit (fun m => ?_) (trace_summable n d ha).hasSum.tendsto_sum_nat
    (trace_summable n d hb).hasSum.tendsto_sum_nat
  have h : Sym (∑ k ∈ Finset.range m, a k • tracePoly n (d k)) := by
    intro i j
    simp only [map_sum, map_smul, trace_sym n _ i j]
  have g := graph_poly h
  simp only [total_eq, map_sum, map_smul, trace_total, smul_smul, mul_comm (a _), he] at g
  exact g

private theorem graph_combination {f g a b : Boundary n} (h : Graph f g) (h' : Graph a b)
    (r s : ℂ) : Graph (r • f + s • a) (r • g + s • b) := by
  obtain ⟨p, hp, hf, hg⟩ := h.seq
  obtain ⟨q, hq, ha, hb⟩ := h'.seq
  refine graph_limit (fun m => ?_) ((hf.const_smul r).add (ha.const_smul s))
    ((hg.const_smul r).add (hb.const_smul s))
  have hs : Sym (r • p m + s • q m) := by
    intro i j
    simp only [map_add, map_smul, hp m i j, hq m i j]
  simpa only [total_eq, map_add, map_smul] using graph_poly hs

variable (γ : ℝ) {t : ℕ → ℂ} {s : ℝ}

/-- Additive analytic lift of the joint logarithmic tilt. -/
def field (B : Outer.Factor (Poisson.p n t s)) (x : Fin n → Circle) : ℂ :=
  ∑ i, ((γ : ℂ) * (∑' k : ℕ, abelMode t s k * (x i : ℂ) ^ (k + 1)) +
    (1 - (γ : ℂ)) * B.g (x i))

/-- Euler derivative of the additive lift. -/
def slope (B : Outer.Factor (Poisson.p n t s)) (x : Fin n → Circle) : ℂ :=
  ∑ i, ((γ : ℂ) * (∑' k : ℕ, radialMode t s k * (x i : ℂ) ^ (k + 1)) +
    (1 - (γ : ℂ)) * B.a.euler (x i))

private theorem radial_abs (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) : Summable fun k => ‖radialMode t s k‖ := by
  simpa using Poisson.radial_summable ht hs 0

theorem graph_field (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (B : Outer.Factor (Poisson.p n t s)) :
    ∃ F H : Boundary n, Graph F H ∧ (∀ x, F x = field γ B x) ∧ (∀ x, H x = slope γ B x) := by
  have ha := summable_abelMode ht hs
  have hb := radial_abs ht hs
  have h := graph_sum (n := n) (fun k => k + 1) ha hb (fun k => by
    simp [Poisson.radial_eq, Complex.real_smul])
  have hc : Summable fun k : ℕ => ‖(k : ℂ) * B.a.coeff k‖ := by
    simpa only [norm_mul, Complex.norm_natCast] using B.a.degree
  have g := graph_sum (n := n) id B.a.finite hc (fun _ => rfl)
  refine ⟨_, _, graph_combination h g γ (1 - (γ : ℂ)), fun x => ?_, fun x => ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul, trace_sum _ ha, trace_sum _ B.a.finite,
      field, Finset.sum_add_distrib, Finset.mul_sum, id_eq, (B.a.eval _).tsum_eq]
  · simp only [add_apply, smul_apply, smul_eq_mul, trace_sum _ hb, trace_sum _ hc,
      slope, Finset.sum_add_distrib, Finset.mul_sum, id_eq, Outer.Series.euler]

theorem norm_exp_field (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (B : Outer.Factor (Poisson.p n t s)) (x : Fin n → Circle) :
    ‖Complex.exp (field γ B x)‖ ^ 2 = tilt γ (Poisson.V t) (Poisson.p n t) s x := by
  rw [Complex.norm_exp, sq, ← Real.exp_add, ← two_mul, tilt, field, Complex.re_sum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← B.modulus, Complex.norm_exp, sq, ← Real.exp_add, Real.log_exp, Poisson.V,
    ite_eq_left hs, Complex.add_re, Complex.mul_re, Complex.mul_re,
    Complex.re_tsum (circle_summable (fun k => k + 1) (summable_abelMode ht hs) (x i))]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

theorem slope_re (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (B : Outer.Factor (Poisson.p n t s)) (x : Fin n → Circle) :
    (slope γ B x).re = ∑ i, (γ * (-Poisson.V' t s (x i)) + (1 - γ) * (B.a.euler (x i)).re) := by
  rw [slope, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Poisson.V', Complex.add_re, Complex.mul_re, Complex.mul_re,
    Complex.re_tsum (circle_summable (fun k => k + 1) (radial_abs ht hs) (x i))]
  simp

end Thermal.Angle
