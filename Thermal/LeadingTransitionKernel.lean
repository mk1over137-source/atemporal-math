/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionPartition

@[expose] public section

/-!
# Cancelling all but one singular power
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {a : ℂ} {I : Set Circle} {g c r : ℝ} {m : ℕ} {p y z : Circle}

/-- Single-coordinate factors after combining the chord with the singularity. -/
def adjusted (a : ℂ) (c g r : ℝ) (z : Circle) :=
  (r * stretch a z) ^ (2 * g) * correction a c g z

theorem adjusted_nonneg (ha : ‖a‖ < 1) (hc : 0 ≤ c) (hr : 0 ≤ r) (g : ℝ) (z : Circle) :
    0 ≤ adjusted a c g r z := mul_nonneg
  (rpow_nonneg (mul_nonneg hr (stretch_pos ha z).le) _) (correction_pos ha hc _ _).le

theorem adjusted_eq (ha : ‖a‖ < 1) (hr : 0 ≤ r) (g c : ℝ) (z : Circle) :
    adjusted a c g r z = r ^ (2 * g) * factor a c g z := by
  rw [adjusted, Real.mul_rpow hr (stretch_pos ha _).le, factor, mul_assoc]

theorem root_identity (ha : ‖a‖ < 1) (hg : 0 < g) {y : Fin (m + 1) → Circle}
    (hy : y ∈ allowed (m + 1) a I) (c : ℝ) :
    den a (y 0) ^ (2 * g) * singular (m + 1) a I c g y =
      insertion m g * Sharp.P m g (others 0 y) * adjusted a c g (den a (y 0)) (y 0) *
        ∏ j, adjusted a c g (dist (y 0) (others 0 y j)) (others 0 y j) := by
  rw [singular, Set.indicator_of_mem hy, sharp_cut hg, Fin.prod_univ_succ,
    adjusted_eq ha (den_pos ha _).le]
  simp_rw [adjusted_eq ha dist_nonneg, Finset.prod_mul_distrib, others_zero]
  ring

theorem stretch_small (ha : ‖a‖ < 1) (hr : Cap.radial a p)
    (hz : 3 / 4 ≤ dist (move a z) p) :
    den a z * stretch a z ≤ 8 := by
  rw [stretch, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (den_pos ha _).ne',
    div_le_iff₀ (den_pos ha _)]
  nlinarith only [hr.safe hz, ha, sq_nonneg (1 - ‖a‖), norm_nonneg a]

theorem power_upper (hg : 0 ≤ g) (hu : g ≤ 1) {b : ℝ}
    (hr : 0 ≤ r) (hb : 1 ≤ b) (he : r ≤ b) : r ^ (2 * g) ≤ b ^ 2 := by
  rw [← Real.rpow_two]
  exact (rpow_le_rpow hr he (by positivity : 0 ≤ 2 * g)).trans
    (rpow_le_rpow_of_exponent_le hb (by linarith))

theorem adjusted_bound (ha : ‖a‖ < 1) (hr : Cap.radial a p) (hc : 0 ≤ c)
    (hg : 0 ≤ g) (hu : g ≤ 1) (hz : 3 / 4 ≤ dist (move a z) p)
    (hv : 0 ≤ r) (he : r ≤ 4 * den a z) :
    adjusted a c g r z ≤ 32 ^ 2 * (1 + c * 64) := by
  have h₁ := mul_le_mul_of_nonneg_right he (stretch_pos ha z).le
  have h₂ := stretch_small ha hr hz
  exact mul_le_mul
    (power_upper hg hu (mul_nonneg hv (stretch_pos ha _).le) (by norm_num)
      (by linarith only [h₁, h₂]))
    (correction_bound ha hr hc hg hz) (correction_pos ha hc _ _).le (by positivity)

end Thermal.Stability.Rate.Leading.Transition
