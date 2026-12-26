/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import Mathlib.Probability.CondVar
import Mathlib.Data.Nat.Choose.Basic

/-! # Variance loss from the time projection

The law of total variance supplies the projection error identity. The two
Brownian variance formulas enter as explicit hypotheses. At fixed trace
parameters, counting just the term with four distinct bins gives an upper
bound for the variance loss.
-/

namespace DensityEstimate
open MeasureTheory ProbabilityTheory

private noncomputable def timeAlpha (grid : Bool) (M : ℕ) : ℝ :=
  if grid then 1/8 else 1/24 - (3*(M:ℝ)-2)/(36*(M:ℝ)^3)

/-- Full variance, with `grid = false` for petals. -/
noncomputable def fullVariance (grid : Bool) (t u : ℝ) : ℝ :=
  t^2/24 + (if grid then 1/8 else 1/24) * u

/-- Variance after retaining the coordinates and projecting to M time bins. -/
noncomputable def timeVariance (grid : Bool) (M : ℕ) (t u : ℝ) : ℝ :=
  let ε : ℝ := if grid then 1 else -1
  timeAlpha grid M * u + ((M:ℝ)^4)⁻¹ * (
    (M.choose 4:ℝ) * t^2 + (3/4:ℝ) * (M.choose 3:ℝ) * (t^2 + u) +
    (M.choose 2:ℝ) * ((t^2 + u)/8 + (1+ε)*(t^2 + 2*u)/18) +
    M * (1+ε)^2 / 288 * (t^2 + 2*u))

section
variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

theorem projection_variance (hm : m ≤ m₀) (hx : MemLp X 2 μ) :
    (∫ ω, (X ω - μ[X | m] ω)^2 ∂μ) = variance X μ - variance μ[X | m] μ := by
  have h := integral_condVar_add_variance_condExp hm hx
  rw [condVar, integral_condExp hm] at h
  exact eq_sub_of_add_eq h

theorem projection_time_error (hm : m ≤ m₀) (hx : MemLp X 2 μ) {grid : Bool}
    {M : ℕ} {T U t u : ℝ} (hX : variance X μ = fullVariance grid T U)
    (hY : variance μ[X | m] μ = timeVariance grid M t u) :
    (∫ ω, (X ω - μ[X | m] ω)^2 ∂μ) = fullVariance grid T U - timeVariance grid M t u := by
  rw [projection_variance hm hx, hX, hY]

end

private theorem choose_four_lower (M : ℕ) :
    (M:ℝ)^4 ≤ 24 * M.choose 4 + 6 * (M:ℝ)^3 := by
  rcases lt_or_ge M 3 with h | h
  · have h' : (M:ℝ) ≤ 6 := by exact_mod_cast (by omega : M ≤ 6)
    rw [pow_succ, mul_comm _ (M:ℝ)]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right h' (by positivity))
  have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.descFactorial_eq_factorial_mul_choose M 4)
  norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub h,
    Nat.cast_sub (show 2 ≤ M by omega), Nat.cast_sub (show 1 ≤ M by omega)] at hc
  have h' : 3 ≤ (M:ℝ) := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) M)]

private theorem time_lower (grid : Bool) (M : ℕ) (T : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    timeAlpha grid M * U + ((M:ℝ)^4)⁻¹ * (M.choose 4 * T^2) ≤ timeVariance grid M T U := by
  unfold timeVariance
  let ε : ℝ := if grid then 1 else -1
  have hε : 0 ≤ 1 + ε := by cases grid <;> norm_num [ε]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  change _ ≤ _ + _ + M.choose 2 * ((T^2 + U)/8 + (1+ε)*(T^2 + 2*U)/18) +
    M * (1+ε)^2 / 288 * (T^2 + 2*U)
  exact ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

private theorem alpha_gap (grid : Bool) {M : ℕ} (hM : 0 < M) :
    (if grid then (1/8 : ℝ) else 1/24) - timeAlpha grid M ≤ 1 / (M:ℝ) := by
  cases grid
  · simp only [timeAlpha, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
    have h : (1:ℝ) ≤ M := by exact_mod_cast hM
    field_simp
    nlinarith
  · simp [timeAlpha]

private theorem quartic_gap {M : ℕ} (hM : 0 < M) :
    1/24 - ((M:ℝ)^4)⁻¹ * M.choose 4 ≤ 2 / (M:ℝ) := by
  field_simp
  linarith only [choose_four_lower M, show 0 ≤ (M:ℝ)^3 by positivity]

/-- At fixed trace parameters the loss from time discretization is at most
a constant divided by the number of bins. -/
theorem timeVariance_gap (grid : Bool) {M : ℕ} (hM : 0 < M) (T : ℝ)
    {U : ℝ} (hU : 0 ≤ U) :
    fullVariance grid T U - timeVariance grid M T U ≤ (2*T^2 + U) / (M:ℝ) := by
  refine (sub_le_sub_left (time_lower grid M T hU) _).trans ?_
  unfold fullVariance
  convert add_le_add (mul_le_mul_of_nonneg_right (alpha_gap grid hM) hU)
    (mul_le_mul_of_nonneg_right (quartic_gap hM) (sq_nonneg T)) using 1 <;> ring

end DensityEstimate
