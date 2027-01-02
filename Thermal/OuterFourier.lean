/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.OuterDefs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# One-sided part of a smooth real periodic logarithm

Three integrations by parts give absolute convergence of the values
and the derivative. The split uses Mathlib's Fourier inversion on the
additive circle of period 2π.
-/

open Filter Topology MeasureTheory
open scoped Real ComplexConjugate ContDiff

noncomputable section

namespace Thermal.Outer

private abbrev positive_period : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

attribute [local instance] positive_period

/-- Angular Fourier coefficients on a full period. -/
def angularCoeff (f : ℝ → ℂ) (k : ℤ) := AddCircle.fourierCoeffOn Real.two_pi_pos f k

variable {f : ℝ → ℂ}

private theorem angular_lift (hf : Function.Periodic f (2 * π)) (k : ℤ) :
    angularCoeff f k = AddCircle.fourierCoeff hf.lift k := by
  rw [angularCoeff, AddCircle.fourierCoeffOn_eq_integral, sub_zero,
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  congr 1


private theorem bound_coeff (f : ℝ → ℂ) : ∃ C : ℝ, ∀ k : ℤ, ‖angularCoeff f k‖ ≤ C := by
  let g := AddCircle.liftIoc (2 * π) 0 f
  refine ⟨∫ x, ‖g x‖ ∂AddCircle.haarAddCircle, fun k => ?_⟩
  have he : angularCoeff f k = AddCircle.fourierCoeff g k := by
    rw [angularCoeff, AddCircle.fourierCoeffOn_eq_integral, sub_zero,
      AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [show g (x : AddCircle (2 * π)) = f x from AddCircle.liftIoc_coe_apply
      (by simpa only [zero_add, Set.uIoc_of_le Real.two_pi_pos.le] using hx)]
  rw [he, AddCircle.fourierCoeff]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul])

private theorem periodic_deriv (h : Function.Periodic f (2 * π)) :
    Function.Periodic (deriv f) (2 * π) := by
  intro x
  rw [← deriv_comp_add_const, show (fun t => f (t + 2 * π)) = f from funext h]

private theorem coeff_deriv_norm (hf : ContDiff ℝ 1 f) (h : Function.Periodic f (2 * π))
    {k : ℕ} (hk : k ≠ 0) :
    ‖angularCoeff (deriv f) k‖ = (k : ℝ) * ‖angularCoeff f k‖ := by
  have he := AddCircle.fourierCoeffOn_of_hasDerivAt Real.two_pi_pos
    (n := (k : ℤ)) (by exact_mod_cast hk) (f' := deriv f)
    (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
    ((ContDiff.deriv' (n := 0) hf).continuous.intervalIntegrable _ _)
  have hd : angularCoeff (deriv f) k = Complex.I * k * angularCoeff f k := by
    unfold angularCoeff
    rw [he, h.eq, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Int.cast_natCast]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hi := Complex.I_ne_zero
    field_simp
  rw [hd, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]

private theorem summable_base (hf : ContDiff ℝ 2 f) (h : Function.Periodic f (2 * π)) :
    Summable (fun k : ℕ => ‖angularCoeff f k‖) := by
  obtain ⟨C, hC⟩ := bound_coeff (deriv (deriv f))
  have hs := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left C
  rw [← summable_nat_add_iff 1] at hs ⊢
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs
  intro j
  let k := j + 1
  change ‖angularCoeff f (k : ℕ)‖ ≤ C * (1 / (k : ℝ) ^ 2)
  have hk : 0 < k := Nat.zero_lt_succ j
  have hck := hC k
  rw [coeff_deriv_norm (ContDiff.deriv' (n := 1) hf) (periodic_deriv h) hk.ne',
    coeff_deriv_norm (hf.of_le (by norm_num)) h hk.ne', ← mul_assoc, ← sq,
    mul_comm] at hck
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  exact hck

/-- Absolute convergence of the ordinary and differentiated nonnegative modes. -/
theorem summable_angular (hf : ContDiff ℝ 3 f) (h : Function.Periodic f (2 * π)) :
    Summable (fun k : ℕ => ‖angularCoeff f k‖) ∧
    Summable (fun k : ℕ => (k : ℝ) * ‖angularCoeff f k‖) := by
  refine ⟨summable_base (hf.of_le (by norm_num)) h, ?_⟩
  apply (summable_base (ContDiff.deriv' (n := 2) hf) (periodic_deriv h)).congr_atTop
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact coeff_deriv_norm (hf.of_le (by norm_num)) h hk.ne'

private theorem coeff_conj (hp : Function.Periodic f (2 * π))
    (hr : ∀ x, conj (f x) = f x) (k : ℤ) :
    angularCoeff f (-k) = conj (angularCoeff f k) := by
  rw [angular_lift hp, angular_lift hp, AddCircle.fourierCoeff, AddCircle.fourierCoeff,
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hre : conj (hp.lift z) = hp.lift z := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact hr t
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, map_mul, hre, AddCircle.fourier_neg]

private theorem fourier_power (x : ℝ) (k : ℕ) :
    AddCircle.fourier (k : ℤ) (x : AddCircle (2 * π)) = (Circle.exp x : ℂ) ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, AddCircle.fourier_zero, pow_zero]
  | succ k ih =>
    rw [Nat.cast_succ, AddCircle.fourier_add, ih, AddCircle.fourier_one,
      AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, pow_succ]

private theorem sum_twice_re (hf : ContDiff ℝ 3 f) (hp : Function.Periodic f (2 * π))
    (hr : ∀ x, conj (f x) = f x) (x : ℝ) :
    HasSum (fun k : ℕ => 2 * (angularCoeff f k * (Circle.exp x : ℂ) ^ k).re)
      ((f x).re + (angularCoeff f 0).re) := by
  let F : C(AddCircle (2 * π), ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hf.continuous⟩
  have hF : AddCircle.fourierCoeff F = angularCoeff f :=
    funext fun k => (angular_lift hp k).symm
  have h := (summable_angular hf hp).1
  have hh : Summable (AddCircle.fourierCoeff F) := by
    rw [hF]
    refine Summable.of_nat_of_neg h.of_norm ?_
    exact Summable.of_norm (by simpa only [coeff_conj hp hr, Complex.norm_conj] using h)
  have hw := Complex.hasSum_re
    (AddCircle.hasSum_fourier_series_apply_of_summable hh (x : AddCircle (2 * π))).nat_add_neg
  rw [hF, AddCircle.fourier_zero, smul_eq_mul, mul_one, Complex.add_re] at hw
  refine hw.congr_fun fun k => ?_
  rw [coeff_conj hp hr, AddCircle.fourier_neg, fourier_power, smul_eq_mul, smul_eq_mul,
    ← map_mul, Complex.add_conj, Complex.ofReal_re]

/-- The logarithm is split by halving its mean and keeping all strictly
positive frequencies. -/
def halfCoeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then angularCoeff f 0 / 2 else angularCoeff f k

/-- Positive-frequency series including half the constant term. -/
def half (f : ℝ → ℂ) (z : Circle) : ℂ := ∑' k : ℕ, halfCoeff f k * (z : ℂ) ^ k

/-- The split for a smooth periodic function is an absolutely convergent analytic series. -/
def halfSeries (hf : ContDiff ℝ 3 f) (hp : Function.Periodic f (2 * π)) :
    Series (half f) := by
  obtain ⟨h₀, h₁⟩ := summable_angular hf hp
  have h : Summable (fun k => ‖halfCoeff f k‖) := by
    apply h₀.congr_atTop
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [halfCoeff, ite_eq_right hk.ne']
  refine ⟨halfCoeff f, h, ?_, fun z => Summable.hasSum ?_⟩
  · apply h₁.congr_atTop
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [halfCoeff, ite_eq_right hk.ne']
  · apply Summable.of_norm
    simpa only [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one] using h

theorem half_re (hf : ContDiff ℝ 3 f) (hp : Function.Periodic f (2 * π))
    (hr : ∀ x, conj (f x) = f x) (x : ℝ) :
    2 * (half f (Circle.exp x)).re = (f x).re := by
  have h := sum_twice_re hf hp hr x
  have h' := (Complex.hasSum_re ((halfSeries hf hp).eval (Circle.exp x))).mul_left (2 : ℝ)
  change HasSum (fun k : ℕ => 2 * (halfCoeff f k * (Circle.exp x : ℂ) ^ k).re) _ at h'
  have hh := h.summable.tsum_eq_zero_add
  have hh' := h'.summable.tsum_eq_zero_add
  rw [h.tsum_eq] at hh
  rw [h'.tsum_eq] at hh'
  simp only [halfCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero, pow_zero, mul_one,
    Complex.div_ofNat_re] at hh hh'
  linarith

end Thermal.Outer
