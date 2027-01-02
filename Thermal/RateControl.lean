/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSelect

@[expose] public section

/-!
# Uniform constants for a prescribed excess

Reserve at least half of the limiting mass to pay for both projection
bounds and the fraction outside the core. The loss is charged separately.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {c s d B γ : ℝ}

/-- Linear loss coefficient for the core. -/
def capCost (m : ℕ) : ℝ := 2 * (m + 1 : ℝ) + m

/-- A common bound for projections, lost mass and the linear cost. -/
def surplusCost (m : ℕ) (c : ℝ) : ℝ := capCost m + 2 * c

theorem capCost_two (m : ℕ) : 2 ≤ capCost m := by
  unfold capCost
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem surplusCost_pos (m : ℕ) (hc : 0 ≤ c) : 0 < surplusCost m c := by
  unfold surplusCost
  linarith [capCost_two m]

theorem scale_positive (γ : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 < scale γ x := by
  unfold scale width
  split
  · positivity
  split <;> positivity

theorem surplus_bounds (m : ℕ) (γ : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hd : 0 ≤ d) (hsmall : capCost m * d ≤ 1 / 2)
    (hb : exp (-threshold (m + 1) γ) * (1 - capCost m * d) ≤ B) :
    let u := exp (-threshold (m + 1) γ) * (c * s)
    let C := surplusCost m c
    let Z := B + u
    0 < Z ∧ (m + 1 : ℝ) * (branchCoeff m γ / (2 * π)) ≤ Z * C ∧
      Z - B ≤ Z * (C * s) ∧
      1 + c * s - C * d ≤ exp (threshold (m + 1) γ) * Z := by
  let θ := threshold (m + 1) γ
  let A := exp (-θ)
  intro u C Z
  have hA : 0 < A := exp_pos _
  have hk := capCost_two m
  have hu : 0 ≤ u := mul_nonneg hA.le (mul_nonneg hc hs)
  have hB : A / 2 ≤ B := by
    calc
      _ = A * (1 / 2) := by ring
      _ ≤ A * (1 - capCost m * d) := mul_le_mul_of_nonneg_left (by linarith) hA.le
      _ ≤ B := hb
  have hz := hB.trans (show B ≤ Z from le_add_of_nonneg_right hu)
  have hZ : 0 < Z := (half_pos hA).trans_le hz
  have ht : 2 ≤ C := hk.trans (le_add_of_nonneg_right (by positivity))
  have he : 2 * c ≤ C := le_add_of_nonneg_left (by linarith)
  refine ⟨hZ, ?_, ?_, ?_⟩
  · have hn : (m + 1 : ℝ) * branchCoeff m γ = A := by simpa [A, θ] using branchCoeff_total m γ
    rw [← mul_div_assoc, hn]
    refine (div_le_self hA.le (by linarith [pi_gt_three] : 1 ≤ 2 * π)).trans ?_
    exact (show A ≤ Z * 2 by linarith).trans (mul_le_mul_of_nonneg_left ht hZ.le)
  · rw [← mul_assoc Z]
    have h : A * c ≤ Z * C := by
      calc
        _ ≤ Z * (2 * c) := by nlinarith
        _ ≤ Z * C := mul_le_mul_of_nonneg_left he hZ.le
    exact le_trans (by dsimp [Z, u, A, θ]; linarith) (mul_le_mul_of_nonneg_right h hs)
  · have h1 : A * (1 + c * s - C * d) ≤ Z := by
      change A * (1 - capCost m * d) ≤ B at hb
      change A * _ ≤ B + A * (c * s)
      unfold C surplusCost
      linarith [mul_nonneg hA.le (mul_nonneg hc hd)]
    change _ ≤ exp θ * Z
    unfold A at h1
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos θ)] at h1
    exact h1

end Thermal.Stability.Rate
