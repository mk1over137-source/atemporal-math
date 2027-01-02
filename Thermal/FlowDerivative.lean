/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Formalization assisted by Codex (OpenAI), 23 December 2026.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiation of the radial Fourier cost

Only finite initial cost is assumed. For positive times a local summable
majorant controls the differentiated series. Frequency k+1 is stored at k.
-/

open Set Filter Topology MeasureTheory

namespace Thermal

/-- The radial Dirichlet sum for an input given by its positive Fourier coefficients. -/
noncomputable def fourierCost (t : ℕ → ℂ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * ‖t k‖ ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) * s)

/-- The Euler derivative of the analytic input at time s, mode by mode. -/
noncomputable def radialMode (t : ℕ → ℂ) (s : ℝ) (k : ℕ) : ℂ :=
  (((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) * s)) • t k

variable {t : ℕ → ℂ} {s : ℝ}

private theorem radialMode_sq (t : ℕ → ℂ) (s : ℝ) (k : ℕ) :
    ‖radialMode t s k‖ ^ 2 =
      (((k : ℝ) + 1) * Real.exp (-2 * ((k : ℝ) + 1) * s)) * (((k : ℝ) + 1) * ‖t k‖ ^ 2) := by
  rw [radialMode, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [show -2 * ((k : ℝ) + 1) * s = -((k : ℝ) + 1) * s + -((k : ℝ) + 1) * s by ring,
    Real.exp_add]
  ring

private theorem radialMode_bound (t : ℕ → ℂ) (hs : 0 < s) {y : ℝ} (hy : s / 2 < y) (k : ℕ) :
    ‖radialMode t y k‖ ^ 2 ≤ 1 / s * (((k : ℝ) + 1) * ‖t k‖ ^ 2) := by
  rw [radialMode_sq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : 0 < (k : ℝ) + 1 := by positivity
  rw [show -2 * ((k : ℝ) + 1) * y = -(2 * ((k : ℝ) + 1) * y) by ring,
    Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hs, one_mul]
  exact le_trans (by nlinarith only [h, hy, mul_pos h (show 0 < 2 * y - s by linarith)])
    (Real.add_one_le_exp _)

private theorem cost_bound (t : ℕ → ℂ) {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    ‖((k : ℝ) + 1) * ‖t k‖ ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) * y)‖ ≤
      ((k : ℝ) + 1) * ‖t k‖ ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) hy

/-- At every strictly positive time the Euler derivative is square-summable. -/
theorem summable_radialMode
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2) (hs : 0 < s) :
    Summable fun k => ‖radialMode t s k‖ ^ 2 := by
  apply Summable.of_norm_bounded (ht.mul_left (1 / s))
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact radialMode_bound t hs (half_lt_self hs) k

private theorem mode_deriv (t : ℕ → ℂ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun z => ((k : ℝ) + 1) * ‖t k‖ ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) * z))
      (-2 * ‖radialMode t y k‖ ^ 2) y := by
  have h := ((hasDerivAt_id' y).const_mul (-2 * ((k : ℝ) + 1))).exp
  refine (h.const_mul _).congr_deriv ?_
  rw [radialMode_sq]
  ring

/-- Differentiate the entire Fourier series, with a summable derivative majorant
on the open interval (s/2,∞). -/
theorem hasDerivAt_fourierCost
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2) (hs : 0 < s) :
    HasDerivAt (fourierCost t) (-2 * ∑' k, ‖radialMode t s k‖ ^ 2) s := by
  have hmem : s ∈ Ioi (s / 2) := half_lt_self hs
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (z : ℝ) => ((k : ℝ) + 1) * ‖t k‖ ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) * z))
    (g' := fun (k : ℕ) (y : ℝ) => -2 * ‖radialMode t y k‖ ^ 2)
    ((ht.mul_left (1 / s)).mul_left ‖(-2 : ℝ)‖) isOpen_Ioi (convex_Ioi _).isPreconnected
    (fun k y _ => mode_deriv t k y) ?_ hmem (ht.of_norm_bounded (cost_bound t hs.le)) hmem
  intro k y hy
  rw [norm_mul, Real.norm_eq_abs (‖_‖ ^ 2), abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (radialMode_bound t hs hy k) (norm_nonneg _)

/-- Right limit at time zero, even for finite-energy input without smoothness. -/
theorem tendsto_fourierCost_zero
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2) :
    Tendsto (fourierCost t) (𝓝[>] 0) (𝓝 (∑' k : ℕ, ((k : ℝ) + 1) * ‖t k‖ ^ 2)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun (z : ℝ) (k : ℕ) => ((k : ℝ) + 1) * ‖t k‖ ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) * z))
    ht (fun k => ?_) ?_
  · have h : Tendsto (fun z : ℝ => Real.exp (-2 * ((k : ℝ) + 1) * z)) (𝓝[>] 0) (𝓝 1) := by
      simpa [ContinuousWithinAt] using
        ((continuous_const.mul continuous_id').rexp.continuousWithinAt
        (x := (0 : ℝ)) (s := Ioi 0) (f := fun z => Real.exp (-2 * ((k : ℝ) + 1) * z)))
    simpa using h.const_mul (((k : ℝ) + 1) * ‖t k‖ ^ 2)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact cost_bound t (le_of_lt hs)

/-- The smoothed Fourier cost decays to zero. -/
theorem tendsto_fourierCost_atTop
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2) :
    Tendsto (fourierCost t) atTop (𝓝 0) := by
  have hs : ∑' _ : ℕ, (0 : ℝ) = 0 := tsum_zero
  rw [← hs]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun (z : ℝ) (k : ℕ) => ((k : ℝ) + 1) * ‖t k‖ ^ 2 *
      Real.exp (-2 * ((k : ℝ) + 1) * z))
    ht (fun k => ?_) ?_
  · have neg : -2 * ((k : ℝ) + 1) < 0 :=
      mul_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hr : Tendsto (fun z : ℝ => -2 * ((k : ℝ) + 1) * z) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg neg
    have he := Real.tendsto_exp_atBot.comp hr
    simpa [Function.comp_def] using he.const_mul (((k : ℝ) + 1) * ‖t k‖ ^ 2)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    exact cost_bound t hz

/-- Positive time also supplies the stronger absolute summability used to
integrate the differentiated analytic series against a marginal. -/
theorem summable_norm_radialMode
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2) (hs : 0 < s) :
    Summable fun k => ‖radialMode t s k‖ := by
  have he := Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hs)
    (f := fun k => (k : ℝ) + 1) (fun _ => le_add_of_nonneg_right zero_le_one)
  apply Summable.of_norm_bounded ((summable_radialMode ht (half_pos hs)).add he)
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hg : ‖radialMode t s k‖ =
      ‖radialMode t (s / 2) k‖ * Real.exp (-s / 2 * ((k : ℝ) + 1)) := by
    simp only [radialMode, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ ((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) * s)),
      abs_of_nonneg (by positivity : 0 ≤ ((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) * (s / 2)))]
    rw [show -((k : ℝ) + 1) * s =
      -((k : ℝ) + 1) * (s / 2) + -s / 2 * ((k : ℝ) + 1) by ring, Real.exp_add]
    ring
  rw [hg]
  have ht' : Real.exp (-s * ((k : ℝ) + 1)) =
      Real.exp (-s / 2 * ((k : ℝ) + 1)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [ht']
  nlinarith [sq_nonneg (‖radialMode t (s / 2) k‖ - Real.exp (-s / 2 * ((k : ℝ) + 1)))]

end Thermal
