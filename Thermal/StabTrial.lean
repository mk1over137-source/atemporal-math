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
# Quantitative improvement of the first angular test

For a centred input the collective first test vanishes. Redistribute a
multiple of the sum of the separate tests between the two families.
The first variations cancel pointwise. The square left over is positive.
-/

open MeasureTheory Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Angle

variable {n : ℕ} {γ : ℝ}

/-- Part of the angular test recovered as a square. -/
def recovery (n : ℕ) (γ : ℝ) : ℝ :=
  γ * (1 - γ) * (2 * ((n : ℝ) + 1) - ((1 - γ) + n * γ)) / ((n : ℝ) + 1)^2

theorem recovery_pos (hγ : 0 < γ) (hg : γ < 1) (n : ℕ) : 0 < recovery n γ := by
  have h : 0 < 2 * ((n : ℝ) + 1) - ((1 - γ) + n * γ) := by
    nlinarith [mul_le_mul_of_nonneg_left hg.le (Nat.cast_nonneg (α := ℝ) n)]
  unfold recovery
  positivity

private def reward (a u : ℂ) : ℝ := 2 * (a * u).re - ‖u‖ ^ 2

private theorem adjust (a v d : ℂ) (b : ℝ) :
    reward a (v + (-b : ℝ) * d) =
      reward a v - 2 * b * (a * d).re + 2 * b * (conj v * d).re - b^2 * ‖d‖^2 := by
  simp only [reward, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem total_adjust (a v : Fin n → ℂ) (d : ℂ) (hd : d = ∑ i, v i) (b : ℝ) :
    ∑ i, reward (a i) (v i + (-b : ℝ) * d) =
      ∑ i, reward (a i) (v i) - 2 * b * ((∑ i, a i) * d).re +
      2 * b * ‖d‖^2 - n * (b^2 * ‖d‖^2) := by
  simp only [adjust, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Complex.re_sum, ← Finset.sum_mul, ← map_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← hd, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

private theorem improve (a v : Fin n → ℂ) (γ : ℝ) :
    let d := ∑ i, v i
    let r := (n : ℝ) + 1
    γ * reward (∑ i, a i) (((1 - γ) / r : ℝ) * d) +
      (1 - γ) * ∑ i, reward (a i) (v i + (-(γ / r) : ℝ) * d) =
      (1 - γ) * ∑ i, reward (a i) (v i) + recovery n γ * ‖d‖^2 := by
  dsimp only
  rw [total_adjust _ _ _ rfl]
  have h (z d : ℂ) (c : ℝ) : reward z (c * d) = 2 * c * (z * d).re - c^2 * ‖d‖^2 := by
    rw [reward, mul_left_comm, Complex.re_ofReal_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [h, recovery]
  field_simp
  ring

private theorem value_integral (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ]
    (a u : Boundary n) : value μ a u = ∫ x, reward (a x) (u x) ∂μ := by
  rw [value, ← integral_const_mul, ← integral_sub]
  · rfl
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

private theorem reward_integrable (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ]
    (a u : Boundary n) : Integrable (fun x => reward (a x) (u x)) μ := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold reward
  fun_prop

private theorem combined (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ]
    (a : Fin n → Boundary n) (u : Boundary n) (v : Fin n → Boundary n) (γ : ℝ) :
    γ * value μ (∑ i, a i) u + (1 - γ) * ∑ i, value μ (a i) (v i) =
    ∫ x, γ * reward (∑ i, a i x) (u x) + (1 - γ) * ∑ i, reward (a i x) (v i x) ∂μ := by
  have hi := integrable_finsetSum Finset.univ (fun i _ => reward_integrable μ (a i) (v i))
  have hj := reward_integrable μ (∑ i, a i) u
  simp only [sum_apply] at hj
  rw [integral_add (hj.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => reward_integrable μ (a i) (v i))]
  simp only [value_integral, sum_apply]

theorem gain_first (ν : Measure Circle) [IsFiniteMeasure ν] (hg : 0 ≤ γ)
    (f : Boundary n) (v : Fin n → Boundary n) (hv : ∀ i, Disk (v i)) :
    ∃ (a : Boundary n) (b : Fin n → Boundary n), Disk a ∧ (∀ i, Disk (b i)) ∧
      trial ν γ f (f * a) (fun i => f * b i) 0 =
      trial ν γ f (f * ContinuousMap.const _ (0 : ℂ)) (fun i => f * v i) 0 +
        recovery n γ * ∫ x, ‖∑ i, v i x‖ ^ 2 ∂law ν γ f := by
  let := law_finite ν hg f
  let d := ∑ i, v i
  let r := (n : ℝ) + 1
  have hd : Disk d := Disk.sum hv
  refine ⟨_, _, hd.smul (((1 - γ) / r : ℝ) : ℂ),
    fun i => (hv i).add (hd.smul ((-(γ / r) : ℝ) : ℂ)), ?_⟩
  rw [trial_value ν hg, trial_value ν hg, combined, combined, ← integral_const_mul,
    ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [d, smul_apply, smul_eq_mul, add_apply, sum_apply, ContinuousMap.const_apply,
      show ∀ a, reward a 0 = 0 by simp [reward], mul_zero, zero_add]
    exact improve (fun i => Z i 0 x) (fun i => v i x) γ
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    first | fun_prop | unfold reward; fun_prop

end Thermal.Angle
