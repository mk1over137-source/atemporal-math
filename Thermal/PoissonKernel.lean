/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.DysonEndpoint
public import Thermal.PotentialDensity
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-!
# Mass, contraction and concentration of the Poisson kernel

Keep the convolution unnormalised to make the two appearances of the Haar mass explicit.
-/

open Real Filter MeasureTheory Set Topology

noncomputable section

namespace Thermal.Poisson

variable {s : ℝ} {ρ : Circle → ℝ}

theorem kernel_symm (s : ℝ) (x y : Circle) : kernel s x y = kernel s y x := by
  simp only [kernel, ← Complex.real_smul, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Circle.norm_coe]
  rw [real_inner_comm]

theorem kernel_mass (ν : Measure Circle) [ν.IsHaarMeasure] (hs : 0 < s) (x : Circle) :
    ∫ y, kernel s x y ∂ν = ν.real univ := by
  let M := ν.real univ
  have hp : M ≠ 0 := by
    rw [show M = (ν univ).toReal from rfl]
    exact (ENNReal.toReal_pos (isOpen_univ.measure_pos ν univ_nonempty).ne'
      (measure_ne_top ν univ)).ne'
  have hm : (∫ _y : Circle, M⁻¹ ∂ν) = ((1 : ℕ) : ℝ) := by
    rw [integral_const, smul_eq_mul, mul_inv_cancel₀ hp, Nat.cast_one]
  have he (k : ℕ) : (∫ z, (z : ℂ) ^ (k + 1) ∂ν) = 0 := by
    simpa using Dyson.mixed_moment ν 0 (k + 1)
  have hz : circleModes ν (fun _ => M⁻¹) = fun _ => 0 := by
    funext k
    rw [circleModes, integral_const_mul, he]
    simp
  have h := p_integral ν (integrable_const M⁻¹) (Nat.zero_lt_succ 0) hm hs x
  simp [hz, p, radialMode, hs, integral_const_mul] at h
  exact ((inv_mul_eq_one₀ hp).mp h.symm).symm

theorem kernel_mass_left (ν : Measure Circle) [ν.IsHaarMeasure] (hs : 0 < s) (y : Circle) :
    ∫ x, kernel s x y ∂ν = ν.real univ := by
  simp_rw [kernel_symm s _ y, kernel_mass ν hs]

/-- Poisson convolution before division by the volume of the circle. -/
def convolution (ν : Measure Circle) (s : ℝ) (ρ : Circle → ℝ) (x : Circle) : ℝ :=
  ∫ y, ρ y * kernel s x y ∂ν

theorem prod_integrable (ν : Measure Circle) [IsFiniteMeasure ν] (hi : Integrable ρ ν)
    (hs : 0 < s) :
    Integrable (fun z : Circle × Circle => ρ z.2 * kernel s z.1 z.2) (ν.prod ν) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (kernel_continuous hs).continuousOn
  exact (hi.comp_snd ν).mul_bdd (kernel_continuous hs).aestronglyMeasurable
    (ae_of_all _ fun y => hC y (mem_univ _))

theorem convolution_integrable (ν : Measure Circle) [IsFiniteMeasure ν] (hi : Integrable ρ ν)
    (hs : 0 < s) : Integrable (convolution ν s ρ) ν :=
  (prod_integrable ν hi hs).integral_prod_left

theorem convolution_bound (ν : Measure Circle) [ν.IsHaarMeasure] (hi : Integrable ρ ν)
    (hs : 0 < s) :
    (∫ x, |convolution ν s ρ x| ∂ν) ≤ (∫ x, |ρ x| ∂ν) * ν.real univ := by
  have h := prod_integrable ν hi.abs hs
  refine (integral_mono (convolution_integrable ν hi hs).abs h.integral_prod_left
    (fun x => ?_)).trans_eq ?_
  · simpa [convolution, norm_mul, abs_of_pos (kernel_pos hs x _)] using
      norm_integral_le_integral_norm (μ := ν) (fun y => ρ y * kernel s x y)
  · rw [integral_integral_swap (f := fun x y => |ρ y| * kernel s x y) h]
    simp_rw [integral_const_mul, kernel_mass_left ν hs, integral_mul_const]

theorem kernel_far {δ : ℝ} (hδ : 0 < δ) (B : ℝ) (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x y : Circle, δ ≤ dist y x → B * kernel s x y ≤ ε := by
  have h : Tendsto (fun s : ℝ => exp (-s)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).neg.rexp
  have he : Tendsto (fun s : ℝ => B * ((1 - exp (-s) ^ 2) / (δ / 2) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((h.pow 2).const_sub 1).div_const ((δ / 2)^2)).const_mul B
  filter_upwards [he.eventually (gt_mem_nhds hε),
    h.eventually (lt_mem_nhds (show 1 - δ / 2 < 1 by linarith)), self_mem_nhdsWithin]
    with s hs hr hpos x y hxy
  have hs' := radius_lt hpos
  have hx : ‖(exp (-s) : ℂ) * x - (x : ℂ)‖ = 1 - exp (-s) := by
    rw [← sub_one_mul, norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hd := norm_sub_le_norm_sub_add_norm_sub (y : ℂ) (exp (-s) * (x : ℂ)) (x : ℂ)
  rw [hx] at hd
  change δ ≤ dist (y : ℂ) (x : ℂ) at hxy
  rw [dist_eq_norm] at hxy
  have hl : δ / 2 ≤ ‖(y : ℂ) - exp (-s) * (x : ℂ)‖ := by
    change 1 - δ / 2 < exp (-s) at hr
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by nlinarith [exp_pos (-s)] : 0 ≤ 1 - exp (-s) ^ 2)
    (by positivity) (pow_le_pow_left₀ (half_pos hδ).le hl 2)) hB) (le_of_lt hs)

theorem near_far_bound {g : Circle → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x y : Circle,
      |(g y - g x) * kernel s x y| ≤ ε * kernel s x y + ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) ε hε
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have h0 := (norm_nonneg _).trans (hC 1 (mem_univ _))
  filter_upwards [kernel_far hδ (C + C) (add_nonneg h0 h0) hε, self_mem_nhdsWithin]
    with s h hs x y
  have hk := kernel_pos hs x y
  rw [abs_mul, abs_of_pos hk]
  rcases lt_or_ge (dist y x) δ with hxy | hxy
  · have hh := hd hxy
    rw [Real.dist_eq] at hh
    exact (mul_le_mul_of_nonneg_right hh.le hk.le).trans (le_add_of_nonneg_right hε.le)
  · have hb := norm_sub_le_of_le (hC y (mem_univ _)) (hC x (mem_univ _))
    exact (mul_le_mul_of_nonneg_right hb hk.le).trans
      ((h x y hxy).trans (le_add_of_nonneg_left (mul_nonneg hε.le hk.le)))

end Thermal.Poisson
