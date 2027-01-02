/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltLine

@[expose] public section

/-!
# The full angular integral in the limiting belt profile
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {m : ℕ} {a c d g x : ℝ}

/-- Simultaneously scaling the two intensities scales the surplus. -/
theorem surplusAt_mul (hg : g ≠ 0) (hd : 0 ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    surplusAt g (d * a) (d * c) = d * surplusAt g a c := by
  rw [surplusAt, surplusAt, Real.mul_rpow hd ha, Real.mul_rpow hd hc, ← mul_add,
    Real.mul_rpow (Real.rpow_nonneg hd _) (add_nonneg (Real.rpow_nonneg ha _)
      (Real.rpow_nonneg hc _)), Real.rpow_rpow_inv hd hg]
  ring

/-- Surplus at the limiting profiles divided by the angular width. -/
def angular (m : ℕ) (g : ℝ) (z : Circle) : ℝ :=
  surplusAt g (1 / (π * dist z 1 ^ 2)) (m / (π * dist z (-1) ^ 2))

private theorem cayley_squares (x : ℝ) :
    dist (Cayley.point x) 1 ^ 2 = 4 * x ^ 2 / (1 + x ^ 2) ∧
    dist (Cayley.point x) (-1) ^ 2 = 4 / (1 + x ^ 2) := by
  have ht : dist (Cayley.point x) 1 = |2 * sin (LogGas.cayley x / 2)| := by
    have h := negativeArc_chord (LogGas.cayley x)
    rw [negativeArc, neg_one_mul] at h
    change dist ((-Circle.exp (LogGas.cayley x) : Circle) : ℂ) ((-1 : Circle) : ℂ) = _ at h
    rw [Circle.coe_neg, Circle.coe_neg, dist_neg_neg] at h
    exact h
  have hp := LogGas.one_add_sq_pos x
  have h : dist (Cayley.point x) 1 ^ 2 = 4 * x ^ 2 / (1 + x ^ 2) := by
    rw [ht, LogGas.cayley, mul_div_cancel_left₀ _ two_ne_zero, sin_arctan,
      sq_abs, mul_pow, div_pow, Real.sq_sqrt hp.le, ← mul_div_assoc]
    norm_num
  refine ⟨h, ?_⟩
  have h₁ := antipodal_squares (Cayley.point x) 1
  rw [h] at h₁
  field_simp at h₁ ⊢
  linarith

private theorem cayley_line (hm : 0 < m) (hg : g ≠ 0) (hx : x ≠ 0) :
    Cayley.jac x * angular m g (Cayley.point x) = m / (2 * π) * line g (√m * x) := by
  have hp : (0 : ℝ) < m := by positivity
  have hs := LogGas.one_add_sq_pos x
  have hc : 0 < (m : ℝ) / (π * (4 / (1 + x ^ 2))) := by positivity
  have h : 1 / (π * (4 * x ^ 2 / (1 + x ^ 2))) =
      (m : ℝ) / (π * (4 / (1 + x ^ 2))) * ((√m * x) ^ 2)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt hp.le]
    field_simp
  obtain ⟨h₁,h₂⟩ := cayley_squares x
  rw [angular, h₁, h₂, h]
  have r := surplusAt_mul hg hc.le (a := ((√m * x) ^ 2)⁻¹) (by positivity) zero_le_one
  rw [mul_one] at r
  rw [r, ← mul_assoc, line]
  congr 1
  rw [Cayley.jac]
  field_simp
  norm_num

private theorem angular_line {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hm : 0 < m) (hg : g ≠ 0) :
    (∫ z, angular m g z ∂ν) =
      m / (2 * π) * ((√m)⁻¹ * ∫ x, line g x) := by
  have hp : (0 : ℝ) < m := by positivity
  have hf : Measurable (angular m g) := by unfold angular surplusAt; fun_prop
  rw [haar_eq_angle hν, ← Cayley.angle_map, integral_map Cayley.measurable_point.aemeasurable
    hf.aestronglyMeasurable]
  change (∫ x, angular m g (Cayley.point x) ∂law volume Cayley.jac) = _
  rw [integral_law _ Cayley.measurable_jac (fun x => (Cayley.jac_pos x).le)]
  have he := Measure.integral_comp_mul_left (line g) (√m)
  rw [abs_of_pos (by positivity), smul_eq_mul] at he
  rw [← he, ← integral_const_mul]
  exact integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun _ hx => cayley_line hm hg hx)

/-- Full angular mass. In particular its positivity proves integrability
of the limiting surplus at the two poles. -/
theorem angular_mass {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hm : 0 < m) (hl : 1 / 2 < g) (hu : g < 1) :
    g * (∫ z, angular m g z ∂ν) = belt (m + 1) g := by
  have hg := one_half_pos.trans hl
  have hp : (0 : ℝ) < m := by positivity
  have hs := Real.sqrt_pos_of_pos hp
  rw [angular_line hν hm hg.ne', line_mass hl hu, belt, Nat.cast_succ, add_sub_cancel_right]
  dsimp only
  rw [show (m : ℝ) / (2 * π) = (√m) ^ 2 / (2 * π) by rw [Real.sq_sqrt hp.le]]
  field_simp
  ring

end Thermal.Stability.Rate.Leading.Belt
