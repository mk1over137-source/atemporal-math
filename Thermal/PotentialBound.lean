/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PotentialLog
public import Thermal.PotentialSingular
public import Thermal.Weighted

@[expose] public section

/-!
# Uniform logarithmic potential estimates under finite entropy

Young's inequality bounds the singularity by a multiple of the entropy
density plus an integrable inverse square-root chord. This works also
when the density vanishes or is unbounded.
-/

open Real MeasureTheory Filter Topology

noncomputable section

namespace Thermal.Poisson

private theorem young {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    a * (-log d) ≤ 2 * |a * log a| + 2 * d ^ (-(1 / 2 : ℝ)) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul]
    positivity
  have he := add_one_le_exp (log d * (-(1 / 2)) - log a)
  rw [exp_sub, exp_log h, ← rpow_def_of_pos hd, le_div_iff₀ h] at he
  linarith [le_abs_self (a * log a)]

private theorem log_bound {a d r : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hu : r ≤ 2) (hl : d ≤ 2 * r) :
    |a * (-log r)| ≤ a * log 2 + 2 * |a * log a| + 2 * d ^ (-(1 / 2 : ℝ)) := by
  have hr : 0 < r := by linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (log_le_log hr hu) ha,
      abs_nonneg (a * log a), rpow_nonneg hd.le (-(1 / 2))]
  · have he := log_le_log hd hl
    rw [log_mul two_ne_zero hr.ne'] at he
    linarith only [mul_le_mul_of_nonneg_left he ha, young ha hd]

private theorem radial_dist {s : ℝ} (hs : 0 < s) (x y : Circle) :
    let r := ‖(y : ℂ) - exp (-s) * (x : ℂ)‖
    r ≤ 2 ∧ dist x y ≤ 2 * r := by
  let z := (exp (-s) : ℂ) * (x : ℂ)
  have hz : ‖z‖ = exp (-s) := by simp [z, Complex.norm_exp]
  have hx : ‖(x : ℂ) - z‖ = 1 - exp (-s) := by
    rw [show (x : ℂ) - z = ↑(1 - exp (-s)) * (x : ℂ) by unfold z; push_cast; ring,
      norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (radius_lt hs).le)]
  have hy : 1 - exp (-s) ≤ ‖(y : ℂ) - z‖ := by
    simpa only [hz, Circle.norm_coe] using norm_sub_norm_le (y : ℂ) z
  constructor
  · exact (norm_sub_le (y : ℂ) z).trans (by rw [hz, Circle.norm_coe]; linarith [radius_lt hs])
  · change dist (x : ℂ) (y : ℂ) ≤ 2 * ‖(y : ℂ) - z‖
    have h := dist_triangle_right (x : ℂ) (y : ℂ) z
    rw [dist_eq_norm (x : ℂ) z, dist_eq_norm (y : ℂ) z, hx] at h
    linarith

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ}

private def majorant (ρ : Circle → ℝ) (x y : Circle) : ℝ :=
  ρ y * log 2 + 2 * |ρ y * log (ρ y)| + 2 * dist x y ^ (-(1 / 2 : ℝ))

private theorem majorant_integrable (hi : Integrable ρ ν)
    (he : Integrable (fun y => ρ y * log (ρ y)) ν) (x : Circle) :
    Integrable (majorant ρ x) ν :=
  ((hi.mul_const (log 2)).add (he.abs.const_mul 2)).add
    ((singular_integrable ν x).const_mul 2)

private theorem majorant_integral (hi : Integrable ρ ν)
    (he : Integrable (fun y => ρ y * log (ρ y)) ν) (x : Circle) :
    (∫ y, majorant ρ x y ∂ν) = ∫ y, majorant ρ 1 y ∂ν := by
  have h : Integrable (fun y => ρ y * log 2 + 2 * |ρ y * log (ρ y)|) ν :=
    (hi.mul_const (log 2)).add (he.abs.const_mul 2)
  unfold majorant
  rw [integral_add h ((singular_integrable ν x).const_mul 2),
    integral_add h ((singular_integrable ν 1).const_mul 2),
    integral_const_mul, integral_const_mul (2 : ℝ) (fun y => dist 1 y ^ (-(1 / 2 : ℝ))),
    integral_singular ν x]

private theorem majorant_le (ν : Measure Circle) [ν.IsHaarMeasure]
    (h0 : ∀ y, 0 ≤ ρ y) {s : ℝ} (hs : 0 < s) (x : Circle) :
    ∀ᵐ y ∂ν, ‖ρ y * -log ‖(y : ℂ) - exp (-s) * (x : ℂ)‖‖ ≤ majorant ρ x y := by
  have := Weighted.haar_nullSingleton ν
  filter_upwards [ν.ae_ne x] with y hy
  exact log_bound (h0 y) (dist_pos.mpr (Ne.symm hy))
    (radial_dist hs x y).1 (radial_dist hs x y).2

theorem V_tendsto (hi : Integrable ρ ν) (h0 : ∀ y, 0 ≤ ρ y)
    (he : Integrable (fun y => ρ y * log (ρ y)) ν) (x : Circle) :
    Tendsto (fun s => V (circleModes ν ρ) s x) (𝓝[>] 0) (𝓝 (circlePotential ν ρ x)) := by
  have := Weighted.haar_nullSingleton ν
  refine Tendsto.congr' (Eventually.mono self_mem_nhdsWithin fun s hs =>
    (V_integral ν hi hs x).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (majorant ρ x)
    (.of_forall fun s => hi.aestronglyMeasurable.mul
      (Measurable.aestronglyMeasurable (by fun_prop))) ?_ (majorant_integrable hi he x) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs using majorant_le ν h0 hs x
  filter_upwards [ν.ae_ne x] with y hy
  rw [dist_comm, show dist y x = ‖(y : ℂ) - (x : ℂ)‖ from dist_eq_norm (y : ℂ) (x : ℂ)]
  have ht : Tendsto (fun s : ℝ => ‖(y : ℂ) - exp (-s) * (x : ℂ)‖)
      (𝓝[>] 0) (𝓝 ‖(y : ℂ) - (x : ℂ)‖) := by
    have hc : Continuous (fun s : ℝ => ‖(y : ℂ) - exp (-s) * (x : ℂ)‖) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  exact (ht.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Subtype.coe_injective.ne hy)))).neg.const_mul _

theorem V_bounded (hi : Integrable ρ ν) (h0 : ∀ y, 0 ≤ ρ y)
    (he : Integrable (fun y => ρ y * log (ρ y)) ν) :
    ∃ A, (∀ s x, |V (circleModes ν ρ) s x| ≤ A) ∧
      ∀ x, |circlePotential ν ρ x| ≤ A := by
  let A := max 0 (∫ y, majorant ρ 1 y ∂ν)
  have h (s : ℝ) (x : Circle) : |V (circleModes ν ρ) s x| ≤ A := by
    by_cases hs : 0 < s
    · rw [V_integral ν hi hs x, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (majorant_integrable hi he x)
        (majorant_le ν h0 hs x)).trans ?_
      rw [majorant_integral hi he]
      exact le_max_right _ _
    · rw [V, ite_eq_right hs, abs_zero]
      exact le_max_left _ _
  exact ⟨A, h, fun x => le_of_tendsto (V_tendsto hi h0 he x).abs
    (.of_forall fun s => h s x)⟩

theorem measurable_circlePotential (ν : Measure Circle) [SFinite ν]
    (hρ : Measurable ρ) : Measurable (circlePotential ν ρ) := by
  have h : Measurable (fun z : Circle × Circle => ρ z.2 * -log (dist z.1 z.2)) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

end Thermal.Poisson
