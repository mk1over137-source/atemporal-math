/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDefs

@[expose] public section

/-!
# The exact entropy offset for a pair of Poisson poles
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius
open scoped ComplexConjugate

/-- Optimal contribution of the heavy pole to the entropy in the limiting frame. -/
def poleConstant (m : ℕ) : ℝ :=
  ((m : ℝ) - 1) * log ((m : ℝ) - 1) + (m + 1 : ℝ) * log (m + 1 : ℝ) -
    2 * m * log m

/-- The marginal entropy with the two components kept separate. -/
def separateMarginal (m : ℕ) (a b : ℂ) : ℝ :=
  -log (1 - ‖a‖ ^ 2) - m * log (1 - ‖b‖ ^ 2) +
    m * log m - (m + 1 : ℝ) * log (m + 1 : ℝ)

variable {m : ℕ} {γ : ℝ} {a b : ℂ}

private theorem threshold_offset (m : ℕ) (hγ : 0 ≤ γ) :
    threshold (m + 1) γ + (1 - γ) * (m * log m - (m + 1 : ℝ) * log (m + 1 : ℝ)) =
      offset (m + 1) γ + (1 + m * γ) * poleConstant m := by
  have hn := Gamma_pos_of_pos (show 0 < 1 + γ * (m + 1 : ℝ) by positivity)
  have hm := Gamma_pos_of_pos (show 0 < 1 + γ * m by positivity)
  have hg := Gamma_pos_of_pos (show 0 < 1 + γ by positivity)
  rw [threshold, singleton_cost hγ, Nat.add_sub_cancel, dysonCost, dysonCost,
    angleCost, angleCost, offset, poleConstant]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [log_div hn.ne' (pow_pos hg _).ne', log_div hm.ne' (pow_pos hg _).ne',
    log_pow, log_pow, Nat.cast_add, Nat.cast_one, log_div hn.ne' (by positivity),
    log_mul (by positivity) hm.ne', log_mul (by positivity) hg.ne']
  ring

/-- This identity separates the invariant depth from the loss due to moving the frame. -/
theorem separate_offset {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (m : ℕ) (hγ : 0 ≤ γ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    threshold (m + 1) γ + (1 - γ) * separateMarginal m a b +
      γ * pairing ν (pool m a b) (pool m a b) =
      offset (m + 1) γ - log (separation a b) +
        (1 + m * γ) * (poleConstant m - ((m : ℝ) - 1) * log (1 - ‖b‖ ^ 2) -
          2 * log ‖1 - a * conj b‖) := by
  have hs : ‖1 - a * conj b‖ ≠ 0 := norm_ne_zero_iff.mpr
    (denominator ha (by rw [Complex.norm_conj]; exact hb.le))
  rw [pool_energy hν m ha hb, separateMarginal, separation,
    log_div (mul_pos (numerator ha) (numerator hb)).ne' (pow_ne_zero _ hs),
    log_mul (numerator ha).ne' (numerator hb).ne', log_pow, Nat.cast_ofNat]
  linarith only [threshold_offset m hγ]

private theorem component_log_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    x * log z + x - y * z ≤ x * (log x - log y) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, (mul_pos hy hz).le]
  rw [← log_div h.ne' hy.ne']
  exact linear_entropy h.le hy hz

/-- The tangent inequality is valid also for a pair of singletons. The first
term then has weight zero even though its optimum is at the boundary. -/
theorem poleConstant_bound (hm : 0 < m) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ((m : ℝ) - 1) * log (1 - ‖b‖ ^ 2) + 2 * log ‖1 - a * conj b‖ ≤ poleConstant m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := zero_lt_one.trans_le hm'
  have h₁ := sub_pos.mpr hb
  have h₂ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg b)
  have hx : 0 < ‖1 - a * conj b‖ := norm_pos_iff.mpr
    (denominator ha (by rw [Complex.norm_conj]; exact hb.le))
  have hs : ‖1 - a * conj b‖ ≤ 1 + ‖b‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_conj]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ha.le)
  rw [show 1 - ‖b‖ ^ 2 = (1 - ‖b‖) * (1 + ‖b‖) by ring,
    log_mul h₁.ne' h₂.ne', poleConstant]
  linarith only [log_le_log hx hs, component_log_bound (sub_nonneg.mpr hm') hp h₁,
    component_log_bound (show (0 : ℝ) ≤ m + 1 by positivity) hp h₂]

end Thermal.Stability.Rate.Leading
