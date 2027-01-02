/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualTrial

@[expose] public section

/-!
# Orthogonality at equality and the first shift
-/

open MeasureTheory MvPolynomial Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Complex (I)

variable {μ : Measure (Fin n → Circle)} [IsFiniteMeasure μ] {A u : Boundary n}

private theorem quad {a b : ℝ} (h : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * b) : a = 0 := by
  have hb : 0 ≤ b := by linarith [h 1, h (-1)]
  have hb' : 0 < b + 1 := by positivity
  have hi := h (a / (b+1))
  field_simp at hi
  by_contra ha
  nlinarith [sq_pos_of_ne_zero ha, mul_nonneg (sq_nonneg a) hb]

private theorem scalar (a u z : ℂ) (r : ℝ) :
    2 * (a * (u + r * z)).re - ‖u + r * z‖ ^ 2 =
    (2 * (a * u).re - ‖u‖ ^ 2) + 2 * r * ((a - conj u) * z).re - r ^ 2 * ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem as_integral (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ] (A u : Boundary n) :
    value μ A u = ∫ x, 2 * (A x * u x).re - ‖u x‖ ^ 2 ∂μ := by
  rw [value, integral_sub, integral_const_mul]
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

private theorem vanish_re (hu : Disk u) (h : Best μ A u)
    {v : Boundary n} (hv : Disk v) :
    (∫ x, ((A x - conj (u x)) * v x).re ∂μ) = 0 := by
  apply quad (b := ∫ x, ‖v x‖ ^ 2 ∂μ)
  intro r
  have hi := h _ (hu.add (hv.smul (r : ℂ)))
  simp only [as_integral, add_apply, smul_apply, smul_eq_mul, scalar] at hi
  rw [integral_sub, integral_add, integral_const_mul (2 * r), integral_const_mul (r ^ 2)] at hi
  · linarith only [hi]
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

/-- Orthogonality against every analytic variation. -/
theorem Best.vanish (h : Best μ A u) (hu : Disk u) {v : Boundary n} (hv : Disk v) :
    (∫ x, (A x - conj (u x)) * v x ∂μ) = 0 := by
  let g := fun x => (A x - conj (u x)) * v x
  have hi : Integrable g μ := Continuous.integrable_of_hasCompactSupport
    (by unfold g; fun_prop) (HasCompactSupport.of_compactSpace _)
  have hr : (∫ x, g x ∂μ).re = ∫ x, (g x).re ∂μ := (integral_re hi).symm
  have hj : (∫ x, g x ∂μ).im = ∫ x, (g x).im ∂μ := (integral_im hi).symm
  apply Complex.ext
  · exact hr.trans (vanish_re hu h hv)
  · have hm := vanish_re hu h (hv.smul I)
    simp only [smul_apply, smul_eq_mul, mul_left_comm _ I, Complex.I_mul_re,
      integral_neg, neg_eq_zero] at hm
    exact hj.trans hm

theorem Best.character {w : ℂ} {k : ℕ}
    (h : Best μ (∑ i, Z i k) (ContinuousMap.const _ w)) (q : MvPolynomial (Fin n) ℂ) :
    (∫ x, (∑ i, (x i : ℂ)^(k+1)) * ev q x ∂μ) = conj w * ∫ x, ev q x ∂μ := by
  have he := h.vanish (disk_const w) (disk_poly q)
  simp only [sum_apply, Z_eval, ContinuousMap.const_apply, sub_mul] at he
  rw [integral_sub, integral_const_mul] at he
  · exact sub_eq_zero.mp he
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

private theorem uniqueness [μ.IsOpenPosMeasure] {p q : Boundary n} (hp : Disk p) (hq : Disk q)
    (h : ∀ u, Disk u → (∫ x, (conj (p x) - conj (q x)) * u x ∂μ) = 0) :
    p = q := by
  have hd : Disk (p-q) := by simpa [sub_eq_add_neg] using hp.add (hq.smul (-1))
  have hz := h _ hd
  simp only [sub_apply, ← map_sub, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal] at hz
  have hr : (∫ x, ‖p x - q x‖ ^ 2 ∂μ) = 0 := by
    simpa using congrArg Complex.re hz
  have hc : Continuous fun x => ‖p x - q x‖ ^ 2 := by fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hr
  exact ContinuousMap.ext fun x => sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (congrFun (Measure.eq_of_ae_eq he hc continuous_const) x)))

theorem Best.sum [μ.IsOpenPosMeasure] {w : ℂ} {k : ℕ} {v : Fin n → Boundary n}
    (hc : Best μ (∑ i, Z i k) (ContinuousMap.const _ w)) (hv : ∀ i, Disk (v i))
    (hi : ∀ i, Best μ (Z i k) (v i)) :
    (∑ i, v i) = ContinuousMap.const _ w := by
  apply uniqueness (Disk.sum hv) (disk_const w) (μ := μ)
  intro u hu
  have hx (i) := (hi i).vanish (hv i) hu
  have hm := hc.vanish (disk_const w) hu
  have ht := congrArg (fun a : Fin n → ℂ => ∑ i, a i) (funext hx)
  rw [← integral_finsetSum, Finset.sum_const_zero] at ht
  · have hi' : Integrable (fun x => ((∑ i, Z i k) x - conj (ContinuousMap.const _ w x)) * u x) μ :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    have hi'' : Integrable (fun x => ∑ i, (Z i k x - conj (v i x)) * u x) μ :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    rw [← sub_eq_zero.mpr (hm.trans ht.symm), ← integral_sub hi' hi'']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [sum_apply, map_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, ← sub_mul]
    ring
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

end Thermal.Angle
