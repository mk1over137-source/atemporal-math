/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourWidth

/-! # Fitting windows and bounding the cost of bad groups -/

namespace FourWalk

/-- The frequency constraint leaves room for every prescribed window. -/
theorem capacity {n g r : ℕ} {u : ℝ} (hn : 0 < n) (hu : 0 < u) (hh : u ≤ 1/2)
    (h : (g : ℝ)^(2*r) ≤ (n : ℝ)^2 * u) :
    (width u : ℝ) * (g : ℝ)^r ≤ (n : ℝ) := by
  have hW : u * (width u : ℝ)^2 ≤ 1 := by
    rcases le_total u (1/256) with hw | hw
    · exact (width_bounds hu hw).2.trans (by norm_num)
    · rw [width_unit hw, Nat.cast_one, one_pow, mul_one]
      exact hh.trans (by norm_num)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (sq_le_sq₀ (by positivity) hn'.le).mp
  rw [mul_pow, ← pow_mul']
  calc
    _ ≤ (width u : ℝ)^2 * ((n : ℝ)^2 * u) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = (n : ℝ)^2 * (u * (width u : ℝ)^2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hW

/-- A lower bound on group capacity turns the window tail into decay in g. -/
theorem tail_cost {n g r : ℕ} {c : ℝ} (hg : 0 < g) (hc : 0 < c)
    (h : g^(r+1) ≤ n) :
    4 * (g : ℝ) * Real.exp (-c * n / (g : ℝ)^r) ≤
      4 * (g : ℝ) * Real.exp (-c * g) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, div_le_iff₀ (by positivity), mul_assoc, ← pow_succ']
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
  exact_mod_cast h

end FourWalk
