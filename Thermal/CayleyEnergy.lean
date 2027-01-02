/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.CayleyDensity

@[expose] public section

/-!
# Energy on the line and circle

Each unordered pair contributes half the sum of the logarithmic length
Jacobians. The continuous density interaction counts both orders.
-/

open MeasureTheory LogGas Real Finset
open scoped ENNReal

noncomputable section

namespace Thermal.Cayley

variable {n : ℕ}

/-- Convert from the unordered pair energy to the ordered sum used by LogGas. -/
theorem ordered_sum {X : Type*} [MetricSpace X] (x : Fin n → X) :
    (∑ i, ∑ j ∈ univ.erase i, -log (dist (x i) (x j))) = 2 * pairSum x := by
  let f (i j : Fin n) := if i < j then -log (dist (x i) (x j)) else 0
  have he : pairSum x = ∑ i, ∑ j, f i j := by
    refine sum_congr rfl fun i _ => ?_
    rw [show Ioi i = univ.filter (i < ·) by ext; simp, sum_filter]
  rw [two_mul, he]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_erase_eq_sub (mem_univ i), ← sum_add_distrib]
  simp only [dist_self, log_zero, neg_zero, sub_zero]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [f, h, h.not_gt]
  · simp [f, h]
  · simp [f, h, h.not_gt, dist_comm (x j)]

private theorem ordered_correction (a : Fin n → ℝ) :
    (∑ i, ∑ j ∈ univ.erase i, (a i + a j) / 2) = (n - 1 : ℝ) * ∑ i, a i := by
  simp only [sum_erase_eq_sub (mem_univ _), ← sum_div, sum_sub_distrib, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

theorem pairSum_points {x : Fin n → ℝ} (hx : Function.Injective x) :
    2 * pairSum (points x) = 2 * pairSum x - (n - 1 : ℝ) * log (det x) := by
  rw [← ordered_sum, ← ordered_sum, log_det, ← ordered_correction (fun i => log (jac (x i))),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j hj => kernel (hx.ne (ne_of_mem_erase hj).symm)

variable {P : (Fin n → ℝ) → ℝ} {ρ : ℝ → ℝ}

/-- Integrability and value of the transformed pair energy. -/
theorem pairs (hP : Measurable P)
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ => volume))
    (hA : Integrable (fun x => P x * log (det x)) (Measure.pi fun _ => volume)) :
    Integrable (fun z => joint P z * pairSum z) (Measure.pi fun _ => angle) ∧
      2 * (∫ z, joint P z * pairSum z ∂Measure.pi (fun _ => angle)) =
        2 * (∫ x, P x * pairSum x ∂Measure.pi (fun _ => volume)) -
          (n - 1 : ℝ) * (∫ x, P x * log (det x) ∂Measure.pi (fun _ => volume)) := by
  have hm : Measurable (fun z => joint P z * pairSum z) := by
    refine (measurable_joint hP).mul ?_
    unfold pairSum
    fun_prop
  rw [configuration_change.integrable hm, configuration_change.integral hm]
  have hh : (fun x => det x * (joint P (points x) * pairSum (points x))) =ᵐ[Measure.pi
      fun _ => volume] fun x => P x * pairSum x - ((n - 1 : ℝ) / 2) * (P x * log (det x)) := by
    filter_upwards [distinct_ae volume] with x hx
    rw [← mul_assoc, pull_joint]
    linear_combination P x / 2 * pairSum_points hx
  have ha := hA.const_mul ((n - 1 : ℝ) / 2)
  refine ⟨(hH.sub ha).congr hh.symm, ?_⟩
  rw [integral_congr_ae hh, integral_sub hH ha, integral_const_mul]
  ring

/-- The logarithmic moment controls the whole absolute Jacobian correction. -/
theorem integrable_log_jac (hm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hmom : Integrable fun x => ρ x * log (1 + |x|)) :
    Integrable fun x => ρ x * log (jac x) := by
  have hb : Integrable fun x => ρ x * bodyLog x := by
    refine hmom.mono' (hm.mul measurable_bodyLog).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_of_nonneg (mul_nonneg (h0 x) (bodyLog_nonneg x))]
    refine mul_le_mul_of_nonneg_left ?_ (h0 x)
    have h := log_le_log (one_add_sq_pos x)
      (show 1 + x ^ 2 ≤ (1 + |x|) ^ 2 by nlinarith [abs_nonneg x, sq_abs x])
    rw [log_pow] at h
    push_cast at h
    unfold bodyLog
    linarith
  refine ((hi.mul_const (log 2)).sub (hb.const_mul 2)).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, log_jac]
  ring

private theorem potential_integral (hm : Measurable ρ) (x : ℝ) :
    ρ x * circlePotential angle (density ρ) (point x) =
      ∫ y, ρ x * ρ y * -log |x - y| -
        ((ρ x * log (jac x)) * ρ y + ρ x * (ρ y * log (jac y))) / 2 := by
  have h : Measurable fun z => density ρ z * -log (dist (point x) z) :=
    (measurable_density hm).mul (by fun_prop)
  rw [circlePotential, point_change.integral h, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume x] with y hy
  rw [← mul_assoc (jac y), pull_density, kernel hy.symm, Real.dist_eq]
  ring

theorem self_energy (hm : Measurable ρ) (hi : Integrable ρ)
    (ha : Integrable fun x => ρ x * log (jac x))
    (hd : Integrable fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * log |z.1 - z.2|) :
    (∫ z, density ρ z * circlePotential angle (density ρ) z ∂angle) =
      (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) -
        (∫ x, ρ x) * (∫ x, ρ x * log (jac x)) := by
  have hk : Measurable fun z : Circle × Circle => density ρ z.2 * -log (dist z.1 z.2) :=
    ((measurable_density hm).comp measurable_snd).mul (by fun_prop)
  have hu : Measurable (circlePotential angle (density ρ)) :=
    (hk.stronglyMeasurable.integral_prod_right' (ν := angle)).measurable
  have hm' : Measurable (fun z => density ρ z * circlePotential angle (density ρ) z) :=
    (measurable_density hm).mul hu
  rw [point_change.integral hm']
  simp only [← mul_assoc (jac _), pull_density, potential_integral hm]
  rw [Measure.volume_eq_prod] at hd
  have h1 := ha.mul_prod hi
  have h2 := hi.mul_prod ha
  have h3 : Integrable (fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * -log |z.1 - z.2|)
      (volume.prod volume) := by simpa only [mul_neg] using! hd.neg
  have h4 : Integrable (fun z : ℝ × ℝ =>
      (ρ z.1 * log (jac z.1) * ρ z.2 + ρ z.1 * (ρ z.2 * log (jac z.2))) / 2)
      (volume.prod volume) := (h1.add h2).div_const 2
  rw [integral_integral_sub h3 h4]
  simp only [integral_div]
  rw [integral_integral_add h1 h2]
  simp only [integral_const_mul, integral_mul_const]
  ring

end Thermal.Cayley
