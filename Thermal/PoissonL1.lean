/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PoissonKernel

@[expose] public section

/-!
# The Poisson family converges in L¹ for arbitrary integrable input

First treat continuous data by concentration and then use density and contraction.
-/

open Real Filter MeasureTheory Set Topology

noncomputable section

namespace Thermal.Poisson

variable {s : ℝ} {ρ g : Circle → ℝ} {n : ℕ}

theorem kernel_int (ν : Measure Circle) [IsFiniteMeasure ν] (hs : 0 < s) (x : Circle) :
    Integrable (kernel s x) ν := by
  simpa using kernel_integrable ν (integrable_const (1 : ℝ)) hs x

theorem convolution_diff (ν : Measure Circle) [ν.IsHaarMeasure] (hi : Integrable g ν)
    (hs : 0 < s) (x : Circle) :
    convolution ν s g x - g x * ν.real univ = ∫ y, (g y - g x) * kernel s x y ∂ν := by
  simp_rw [sub_mul]
  rw [integral_sub (kernel_integrable ν hi hs x) ((kernel_int ν hs x).const_mul _),
    integral_const_mul, kernel_mass ν hs]
  rfl

private theorem convolution_uniform (ν : Measure Circle) [ν.IsHaarMeasure]
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x : Circle,
      |convolution ν s g x - g x * ν.real univ| ≤ 2 * ε * ν.real univ := by
  have hi : Integrable g ν :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  filter_upwards [near_far_bound hg hε, self_mem_nhdsWithin] with s he hs x
  have ha := (kernel_int ν hs x).const_mul ε
  have hb := kernel_integrable ν (hi.sub (integrable_const (g x))) hs x
  rw [convolution_diff ν hi hs x]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono hb.abs (ha.add (integrable_const ε)) (he x)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add ha (integrable_const ε), integral_const_mul, kernel_mass ν hs,
    integral_const, smul_eq_mul]
  ring

private theorem continuous_estimate (ν : Measure Circle) [ν.IsHaarMeasure] (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∫ x, |convolution ν s g x - g x * ν.real univ| ∂ν) ≤ 2 * ε * (ν.real univ)^2 := by
  have hi : Integrable g ν :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  filter_upwards [convolution_uniform ν hg hε, self_mem_nhdsWithin] with s he hs
  have hi' := ((convolution_integrable ν hi hs).sub (hi.mul_const (ν.real univ))).abs
  refine (integral_mono hi' (integrable_const _) he).trans_eq ?_
  rw [integral_const, smul_eq_mul]
  ring

private theorem error_add (ν : Measure Circle) (hi : Integrable ρ ν)
    (hg : Integrable g ν) (hs : 0 < s) (x : Circle) :
    |convolution ν s ρ x - ρ x * ν.real univ| ≤
      |convolution ν s (ρ - g) x| + |convolution ν s g x - g x * ν.real univ| +
      |ρ x - g x| * ν.real univ := by
  have he : convolution ν s (ρ - g) x = convolution ν s ρ x - convolution ν s g x := by
    simp only [convolution, Pi.sub_apply, sub_mul]
    rw [integral_sub (kernel_integrable ν hi hs x) (kernel_integrable ν hg hs x)]
  have h := abs_sub (convolution ν s ρ x - convolution ν s g x +
      (convolution ν s g x - g x * ν.real univ)) ((ρ x - g x) * ν.real univ)
  rw [abs_mul, abs_of_nonneg measureReal_nonneg] at h
  rw [he]
  convert h.trans (add_le_add_left (abs_add_le _ _) _) using 2
  ring

private theorem approximate_estimate (ν : Measure Circle) [ν.IsHaarMeasure]
    (hi : Integrable ρ ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (∫ x, |convolution ν s ρ x - ρ x * ν.real univ| ∂ν) ≤
      ε * (2 * ν.real univ + 2 * (ν.real univ)^2) := by
  obtain ⟨g, _, he, hc, hg⟩ := hi.exists_hasCompactSupport_integral_sub_le hε
  filter_upwards [continuous_estimate ν hc hε, self_mem_nhdsWithin] with s h hs
  let M := ν.real univ
  have h1 := (convolution_integrable ν (hi.sub hg) hs).abs
  have h2 := ((convolution_integrable ν hg hs).sub (hg.mul_const M)).abs
  have h3 := (hi.sub hg).abs.mul_const M
  have h4 := ((convolution_integrable ν hi hs).sub (hi.mul_const M)).abs
  refine (integral_mono h4 ((h1.add h2).add h3) (error_add ν hi hg hs)).trans ?_
  rw [integral_add' (h1.add h2) h3, integral_add' h1 h2, integral_mul_const]
  have he' : (∫ x, |(ρ - g) x| ∂ν) * M ≤ ε * M :=
    mul_le_mul_of_nonneg_right he measureReal_nonneg
  refine (add_le_add (add_le_add ((convolution_bound ν (hi.sub hg) hs).trans he') h)
    he').trans_eq ?_
  unfold M
  ring

theorem convolution_L1 (ν : Measure Circle) [ν.IsHaarMeasure] (hi : Integrable ρ ν) :
    Tendsto (fun s => ∫ x, |convolution ν s ρ x - ρ x * ν.real univ| ∂ν)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (integral_nonneg fun _ => abs_nonneg _), fun ε hε => ?_⟩
  let A := 2 * ν.real univ + 2 * (ν.real univ)^2
  have hA : 0 < A + 1 := by unfold A; positivity
  filter_upwards [approximate_estimate ν hi (div_pos hε hA)] with s hs
  exact hs.trans_lt (by
    change ε / (A + 1) * A < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ hA]
    linarith)

theorem p_L1 (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hi : Integrable ρ ν) (hn : 0 < n) (hmass : ∫ x, ρ x ∂ν = n) :
    Tendsto (fun s => ∫ x, |p n (circleModes ν ρ) s x / (2 * π) - ρ x / n| ∂ν)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (convolution_L1 ν hi).div_const ((n : ℝ) * (2 * π))
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [p_integral ν hi hn hmass hs x, hν,
    ← abs_of_pos (show 0 < (n : ℝ) * (2 * π) by positivity), ← abs_div]
  congr 1
  unfold convolution
  field_simp

end Thermal.Poisson
