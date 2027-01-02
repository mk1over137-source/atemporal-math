/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabRate
public import Thermal.EqualDiskMeasure
public import Thermal.PoissonKernel

@[expose] public section

/-!
# A backward shift controls every moment of the smoothed marginal
-/

open MeasureTheory Filter Real
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Angle

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Thermal.Outer Thermal.Poisson Set

variable {q : Circle → ℝ}

private theorem tail_zero (B : Factor q) (z : Circle) :
    ratioTerm B z 0 = (Complex.exp (B.g z) - B.b.coeff 0) / Complex.exp (B.g z) := by
  have ht := (B.b.eval z).summable.tsum_eq_zero_add
  rw [(B.b.eval z).tsum_eq] at ht
  simp only [pow_zero, mul_one] at ht
  unfold ratioTerm rem wave
  rw [eq_sub_of_add_eq' ht.symm]

private theorem outer_cont (B : Factor q) : Continuous fun z => Complex.exp (B.g z) := by
  obtain ⟨a, -, ha⟩ := disk_series B.b.coeff B.b.finite (0 : Fin 1)
  have h (z : Circle) : Complex.exp (B.g z) = a (fun _ => z) :=
    ((ha (fun _ => z)).trans (B.b.eval z).tsum_eq).symm
  simp_rw [h]
  fun_prop

theorem first_cont (B : Factor q) : Continuous (firstTest B) := by
  have hc := outer_cont B
  unfold firstTest
  simp_rw [tail_zero]
  exact ((hc.sub continuous_const).div hc fun z => Complex.exp_ne_zero _).div
    continuous_subtypeVal Circle.coe_ne_zero

private theorem outer_orthogonal (ν : Measure Circle) [ν.IsHaarMeasure] (B : Factor q) (k : ℕ) :
    (∫ z, Complex.exp (B.g z) * (z : ℂ) ^ (k+1) ∂ν) = 0 := by
  let f (j : ℕ) (z : Circle) := B.b.coeff j * (z : ℂ)^(j+k+1)
  have hi (j : ℕ) : Integrable (f j) ν :=
    Continuous.integrable_of_hasCompactSupport (by unfold f; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hs : Summable fun j => ∫ z, ‖f j z‖ ∂ν := by
    simpa [f, norm_mul, norm_pow, Circle.norm_coe, integral_const, smul_eq_mul] using
      B.b.finite.mul_left (ν.real univ)
  have hf (z : Circle) : HasSum (fun j => f j z) (Complex.exp (B.g z) * (z : ℂ) ^ (k+1)) := by
    simpa only [f, add_assoc, pow_add, mul_assoc] using (B.b.eval z).mul_right ((z : ℂ)^(k+1))
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have hz (l : ℕ) : (∫ z, (z : ℂ) ^ (l+1) ∂ν) = 0 := by
    simpa using Dyson.mixed_moment ν 0 (l+1)
  simp_rw [fun z => (hf z).tsum_eq] at h
  simpa [f, integral_const_mul, hz] using h.tsum_eq.symm

private theorem test_cancel (B : Factor q) (z : Circle) :
    (q z : ℂ) - Complex.exp (B.g z) * conj (B.b.coeff 0) =
      (q z : ℂ) * conj (ratioTerm B z 0) := by
  rw [tail_zero, map_div₀, map_sub, ← B.modulus, Complex.ofReal_pow, ← Complex.mul_conj']
  field_simp

theorem moment_first (ν : Measure Circle) [ν.IsHaarMeasure] (B : Factor q) (k : ℕ)
    {A : ℝ} (hb : ∀ z, q z ≤ A) :
    ‖∫ z, (q z : ℂ) * (z : ℂ) ^ (k+1) ∂ν‖ ≤ A * ∫ z, ‖firstTest B z‖ ∂ν := by
  have hc : Continuous q := by
    rw [← funext B.modulus]
    exact (outer_cont B).norm.pow 2
  let u := fun z : Circle => Complex.exp (B.g z) * (z : ℂ) ^ (k+1) * conj (B.b.coeff 0)
  have hu : ∫ z, u z ∂ν = 0 := by
    unfold u
    rw [integral_mul_const, outer_orthogonal, zero_mul]
  have hi : Integrable u ν := by
    have := outer_cont B
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold u
    fun_prop
  have hj : Integrable (fun z : Circle => (q z : ℂ) * (z : ℂ) ^ (k+1)) ν :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [← sub_zero (∫ z, (q z : ℂ) * (z : ℂ) ^ (k+1) ∂ν), ← hu, ← integral_sub hj hi,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le
    (((first_cont B).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul A)
  refine ae_of_all _ fun z => ?_
  dsimp [u]
  rw [mul_right_comm (Complex.exp _), ← sub_mul, test_cancel, norm_mul, norm_pow,
    Circle.norm_coe, one_pow, mul_one, norm_mul, Complex.norm_conj, firstTest, norm_div,
    Circle.norm_coe, div_one, Complex.norm_real, Real.norm_of_nonneg (by rw [← B.modulus]; positivity)]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

end Thermal.Angle
