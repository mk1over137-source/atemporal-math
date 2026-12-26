/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

/-! # Mean absolute error for complex empirical averages -/
open MeasureTheory ProbabilityTheory

namespace DensityEstimate

private theorem complex_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℂ} (h : MemLp f 2 μ) :
    (∫ w, ‖f w - ∫ x, f x ∂μ‖ ^ 2 ∂μ) =
      variance (fun x => (f x).re) μ + variance (fun x => (f x).im) μ := by
  have hf : Integrable f μ := h.integrable (by norm_num)
  have hsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hr : MemLp (fun x => (f x).re) 2 μ := h.re
  have hi : MemLp (fun x => (f x).im) 2 μ := h.im
  rw [variance_eq_integral hr.aemeasurable, variance_eq_integral hi.aemeasurable,
    ← integral_add]
  case hf => exact (hr.sub (memLp_const _)).integrable_sq
  case hg => exact (hi.sub (memLp_const _)).integrable_sq
  apply integral_congr_ae
  filter_upwards with w
  have hre : (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := integral_re hf
  have him : (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im := integral_im hf
  simp only [hsq, Complex.sub_re, Complex.sub_im, hre, him]

private theorem unit_variance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℂ} (h : MemLp f 2 μ) (hb : ∀ x, ‖f x‖ ≤ 1) :
    variance (fun x => (f x).re) μ + variance (fun x => (f x).im) μ ≤ 1 := by
  have hr : MemLp (fun x => (f x).re) 2 μ := h.re
  have hi : MemLp (fun x => (f x).im) 2 μ := h.im
  refine (add_le_add (variance_le_expectation_sq hr.aestronglyMeasurable)
    (variance_le_expectation_sq hi.aestronglyMeasurable)).trans ?_
  simp only [Pi.pow_apply]
  rw [← integral_add hr.integrable_sq hi.integrable_sq]
  refine (integral_mono (hr.integrable_sq.add hi.integrable_sq)
    (integrable_const (1 : ℝ)) ?_).trans (by simp)
  intro w
  change (f w).re ^ 2 + (f w).im ^ 2 ≤ 1
  rw [← sub_eq_iff_eq_add'.mp (Complex.sq_norm_sub_sq_re (f w))]
  simpa using pow_le_pow_left₀ (norm_nonneg _) (hb w) 2

private theorem variance_sum {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (h : MemLp f 2 μ) (N : ℕ) :
    variance (fun w : Fin N → ℝ => ∑ i, f (w i)) (Measure.pi (fun _ : Fin N => μ)) =
      N * variance f μ := by
  have hv := variance_sum_pi (μ := fun _ : Fin N => μ) (X := fun _ => f) (fun _ => h)
  have he : (∑ i, fun w : Fin N → ℝ => f (w i)) =
      (fun w : Fin N → ℝ => ∑ i, f (w i)) := by
    ext
    rw [Finset.sum_apply]
  rw [← he, hv]
  simp

private theorem norm_error {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {S : Ω → ℂ} (hs : MemLp S 2 ν) :
    (∫ w, ‖S w - ∫ x, S x ∂ν‖ ∂ν) ^ 2 ≤
      variance (fun w => (S w).re) ν + variance (fun w => (S w).im) ν := by
  rw [← complex_variance hs]
  have hv := variance_nonneg (fun w => ‖S w - ∫ x, S x ∂ν‖) ν
  have hn : MemLp (fun w => ‖S w - ∫ x, S x ∂ν‖) 2 ν := (hs.sub (memLp_const _)).norm
  rw [variance_eq_sub hn] at hv
  exact sub_nonneg.mp hv

private theorem sum_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℂ}
    (h : MemLp f 2 μ) (hb : ∀ x, ‖f x‖ ≤ 1) (N : ℕ) :
    (∫ w : Fin N → ℝ, ‖(∑ i, f (w i)) - N * ∫ x, f x ∂μ‖
      ∂Measure.pi (fun _ : Fin N => μ)) ≤ Real.sqrt N := by
  let ν := Measure.pi (fun _ : Fin N => μ)
  let S (w : Fin N → ℝ) := ∑ i, f (w i)
  have hw (i : Fin N) : MemLp (fun w : Fin N → ℝ => f (w i)) 2 ν :=
    h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => μ) i)
  have hs : MemLp S 2 ν := memLp_finsetSum _ (fun i _ => hw i)
  have he : (∫ w, S w ∂ν) = N * ∫ x, f x ∂μ := by
    unfold S
    rw [integral_finsetSum _ (fun i _ => (hw i).integrable (by norm_num))]
    have hw' (i : Fin N) : (∫ w, f (w i) ∂ν) = ∫ x, f x ∂μ :=
      integral_comp_eval (μ := fun _ : Fin N => μ) (i := i) h.aestronglyMeasurable
    simp [hw']
  rw [← he]
  apply Real.le_sqrt_of_sq_le
  refine (norm_error hs).trans ?_
  simp only [S, Complex.re_sum, Complex.im_sum]
  rw [variance_sum (f := fun x => (f x).re) h.re, variance_sum (f := fun x => (f x).im) h.im,
    ← mul_add]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (unit_variance h hb)

/-- The expected norm of the error of a complex empirical mean for independent
observations of a function taking values in the closed unit disk. -/
theorem empirical_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    (f : ℝ → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ w : Fin N → ℝ, ‖(N : ℂ)⁻¹ * (∑ i, f (w i)) - ∫ x, f x ∂μ‖
      ∂Measure.pi (fun _ : Fin N => μ)) ≤ 1 / Real.sqrt N := by
  have h : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable 1 (.of_forall hb)
  have hscale (z y : ℂ) : ‖(N : ℂ)⁻¹ * z - y‖ = (N : ℝ)⁻¹ * ‖z - N * y‖ := by
    have hn : (N : ℂ) ≠ 0 := by positivity
    rw [← Complex.norm_natCast, ← norm_inv, ← norm_mul, mul_sub, inv_mul_cancel_left₀ hn]
  simp_rw [hscale]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (sum_bound h hb N) (by positivity)).trans_eq ?_
  rw [← div_eq_inv_mul, div_eq_div_iff (by positivity) (by positivity), ← sq,
    Real.sq_sqrt (by positivity), one_mul]

end DensityEstimate
