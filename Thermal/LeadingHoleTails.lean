/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingHoleRelative

@[expose] public section

/-!
# Common lower and upper comparisons on two disjoint caps
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Hole


variable {δ x : ℝ} {m : ℕ} {z : Circle}

/-- The narrow cap assigned to the singleton. -/
def northCap (δ : ℝ) := Metric.ball (1 : Circle) δ

/-- The opposite cap assigned to the other particles. -/
def southCap (δ : ℝ) := Metric.ball (-1 : Circle) δ

theorem separate (hδ : δ < 1 / 2) : northCap δ ⊆ (southCap δ)ᶜ := by
  intro z hz hs
  have he := dist_triangle_left (1 : Circle) (-1) z
  rw [opposite_distance] at he
  linarith only [hδ, he, Metric.mem_ball.mp hz, Metric.mem_ball.mp hs]

theorem lower_left (hx : 0 ≤ x) (z : Circle) :
    ((2 * π)⁻¹ / 2) * width x ≤ balancedA x z := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact poissonP_floor (exp_pos _) (poleAt_norm hx) z

theorem lower_right (hm : 0 < m) (hx : 0 ≤ x) (z : Circle) :
    ((2 * π)⁻¹ / 2) * width x ≤ balancedC m x z := by
  have ha : ‖-poleAt x‖ = 1 - width x := by rw [norm_neg, poleAt_norm hx]
  have hp : ‖-poleAt x‖ < 1 := by rw [norm_neg]; exact poleAt_internal hx
  have hn : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact (poissonP_floor (exp_pos _) ha z).trans
    (le_mul_of_one_le_left (poissonP_pos hp z).le hn)

/-- Coefficient for both wrong-side bounds. -/
def tailCoeff (m : ℕ) (δ : ℝ) := ((m : ℝ) + 1) * (3 / δ ^ 2)

private theorem tail_raw (hδ : 0 < δ) {r : ℝ} (hr : δ ≤ r) (x : ℝ) :
    3 * width x / r ^ 2 ≤ 3 / δ ^ 2 * width x := by
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (exp_pos _).le)
    (by positivity) (pow_le_pow_left₀ hδ.le hr 2)

theorem upper_left (m : ℕ) (hδ : 0 < δ) (hw : width x ≤ 1 / 2)
    (hz : z ∈ (northCap δ)ᶜ) : balancedA x z ≤ tailCoeff m δ * width x := by
  have hr : δ ≤ dist z 1 := not_lt.mp (fun he => hz (Metric.mem_ball.mpr he))
  have ha := (north_majorants (show 0 < width x from exp_pos _) hw
    (dist_pos.mp (hδ.trans_le hr))).1
  rw [south, neg_neg] at ha
  refine (ha.trans (tail_raw hδ hr x)).trans ?_
  rw [tailCoeff, mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg (by positivity) (exp_pos _).le) (by linarith)

theorem upper_right (m : ℕ) (hδ : 0 < δ) (hw : width x ≤ 1 / 2)
    (hz : z ∈ (southCap δ)ᶜ) : balancedC m x z ≤ tailCoeff m δ * width x := by
  have hr : δ ≤ dist z (-1) := not_lt.mp (fun he => hz (Metric.mem_ball.mpr he))
  have ha := (south_majorants (show 0 < width x from exp_pos _) hw
    (dist_pos.mp (hδ.trans_le hr))).1
  rw [tailCoeff, mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (ha.trans (tail_raw hδ hr x))
    (poissonP_pos (south_interior (exp_pos _) (by linarith : width x ≤ 1)) z).le
    (by positivity)

end Thermal.Stability.Rate.Leading.Hole
