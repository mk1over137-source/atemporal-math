/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltAngle

@[expose] public section

/-!
# The two profiles after dividing by the angular width
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

open Mobius

variable {m : ℕ} {x d g δ : ℝ} {z : Circle}

/-- A Poisson density divided by the width. Its denominator extends to
width zero away from the assigned pole. -/
def radial (d w : ℝ) : ℝ := (2 - d) / (2 * π * (d ^ 2 + (1 - d) * w ^ 2))

private theorem radial_eq (hx : 0 ≤ x) (z : Circle) :
    poissonP (-poleAt x) z = width x * radial (width x) (dist z (-1)) := by
  have h : width x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  change (2 * π)⁻¹ * K (south (width x)) z = _
  rw [south_kernel h, radial]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Both scaled densities use the same scalar kernel. -/
theorem balanced_scaled (m : ℕ) (hx : 0 ≤ x) (z : Circle) :
    balancedA x z = width x * radial (width x) (dist z 1) ∧
    balancedC m x z = width x * (m * radial (width x) (dist z (-1))) := by
  have h : poissonP (poleAt x) z = poissonP (-poleAt x) (-z) := by
    simp only [poissonP, K, norm_neg, Circle.coe_neg, neg_mul_neg]
  have hd : dist (-z) (-1) = dist z 1 := by
    change dist ((-z : Circle) : ℂ) ((-1 : Circle) : ℂ) = _
    rw [Circle.coe_neg, Circle.coe_neg, dist_neg_neg]
    rfl
  constructor
  · rw [balancedA, h, radial_eq hx, hd]
  rw [balancedC, radial_eq hx, mul_left_comm]

theorem pool_sum (m : ℕ) (x : ℝ) (z : Circle) :
    balancedPool m x z = balancedA x z + balancedC m x z := by
  unfold balancedPool pool balancedA balancedC poissonP
  ring

/-- The normalized integrand on the fixed belt. -/
def model (m : ℕ) (q : ℝ × ℝ × Circle) : ℝ :=
  surplusAt q.1 (radial q.2.1 (dist q.2.2 1)) (m * radial q.2.1 (dist q.2.2 (-1)))

theorem model_zero (m : ℕ) (g : ℝ) (z : Circle) : model m (g, 0, z) = angular m g z := by
  have he (w : ℝ) : radial 0 w = 1 / (π * w ^ 2) := by
    rw [radial, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero, one_mul,
      mul_assoc]
    simpa only [mul_one] using mul_div_mul_left (1 : ℝ) (π * w ^ 2) (two_ne_zero : (2 : ℝ) ≠ 0)
  simp only [model, he, angular, mul_one_div]

theorem beltS_scaled (m : ℕ) (hg : 0 < g) (hx : 0 ≤ x) (z : Circle) :
    (beltS m g x z - balancedPool m x z) / width x = model m (g, width x, z) := by
  have hd : 0 < width x := exp_pos _
  have ha := (poissonP_pos (poleAt_internal hx) z).le
  have hc : 0 ≤ balancedC m x z := mul_nonneg (Nat.cast_nonneg _)
    (poissonP_pos (by rw [norm_neg]; exact poleAt_internal hx) _).le
  change 0 ≤ balancedA x z at ha
  obtain ⟨he,he'⟩ := balanced_scaled m hx z
  rw [he] at ha
  rw [he'] at hc
  rw [beltS, pool_sum, sub_add_eq_sub_sub]
  change surplusAt g (balancedA x z) (balancedC m x z) / width x = _
  rw [he, he', surplusAt_mul hg.ne' hd.le (nonneg_of_mul_nonneg_right ha hd)
      (nonneg_of_mul_nonneg_right hc hd), mul_div_cancel_left₀ _ hd.ne']
  rfl

theorem closed_belt (δ : ℝ) : IsClosed (beltG δ) :=
  (Metric.isOpen_ball.union Metric.isOpen_ball).isClosed_compl

theorem belt_dist (hz : z ∈ beltG δ) : δ ≤ dist z 1 ∧ δ ≤ dist z (-1) := by
  simpa only [beltG, mem_compl_iff, mem_union, Metric.mem_ball, not_or, not_lt] using hz

theorem model_continuous (m : ℕ) {q : ℝ × ℝ × Circle} (hγ : 0 < q.1)
    (hd : q.2.1 < 1) (hδ : 0 < δ) (hz : q.2.2 ∈ beltG δ) :
    ContinuousAt (model m) q := by
  obtain ⟨ha,hb⟩ := belt_dist hz
  have hc := sub_pos.mpr hd
  have hA : 0 < dist q.2.2 1 := hδ.trans_le ha
  have hB : 0 < dist q.2.2 (-1) := hδ.trans_le hb
  have hx : ContinuousAt (fun y : ℝ × ℝ × Circle => radial y.2.1 (dist y.2.2 1)) q := by
    unfold radial
    fun_prop (disch := positivity)
  have hy : ContinuousAt (fun y : ℝ × ℝ × Circle => m * radial y.2.1 (dist y.2.2 (-1))) q := by
    unfold radial
    fun_prop (disch := positivity)
  have hg : ContinuousAt (fun y : ℝ × ℝ × Circle => y.1) q := by fun_prop
  exact (((hx.rpow hg (Or.inr hγ)).add (hy.rpow hg (Or.inr hγ))).rpow
    (hg.inv₀ hγ.ne') (Or.inr (inv_pos.mpr hγ))).sub hx |>.sub hy

end Thermal.Stability.Rate.Leading.Belt
