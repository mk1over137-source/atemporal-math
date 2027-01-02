/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabCompactLocal
public import Thermal.StabTangentLimit

@[expose] public section

/-!
# Vanishing energy relative to an entropy scale

Two moment conditions suffice. The unscaled convergence controls the mass of
short arcs. The rescaled convergence treats the continuous part of the
logarithmic kernel. No upper bound on the entropy is used in the limit.
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal.Stability

open Poisson

variable {n : ℕ}

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : ℕ → Circle → ℝ}

private theorem local_limit (hν : ν.real univ = 2 * π) (hn : 0 < n)
    (h0 : ∀ j x, 0 ≤ ρ j x) (hm : ∀ j, ∫ x, ρ j x ∂ν = n)
    (hS : ∀ j, Integrable (fun y => ρ j y * log (ρ j y)) ν)
    (hraw : ∀ k, Tendsto (fun j => circleModes ν (ρ j) k) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    let c := (n : ℝ) / (2 * π)
    ∀ᶠ j in atTop, ∀ z, localMass ν (ρ j) r z ≤ c * √r * (1 + 2 * chordMass ν) := by
  let c := (n : ℝ) / (2 * π)
  let u j z := (ρ j z - c) / c
  have hc : 0 < c := by unfold c; positivity
  have hi (j) := Integrable.of_integral_ne_zero ((hm j).trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have hu (j) : Integrable (u j) ν := ((hi j).sub' (integrable_const c)).div_const _
  have hs (j) := scaled_bound hν hn (h0 j) (hm j) (hS j) _ le_rfl
  have hmod (k) : Tendsto (fun j => circleModes ν (u j) k) atTop (𝓝 0) := by
    have he (j) : circleModes ν (u j) k = circleModes ν (ρ j) k / (c : ℂ) := by
      simpa only [u, div_one, Complex.ofReal_one] using scaled_mode (hi j) c 1 k
    simp only [he]
    simpa only [zero_div] using (hraw k).div_const (c : ℂ)
  exact eventual_local_mass hi h0 hc hr fun _ hh =>
    one_limit ν hu (fun j => (hs j).2.2.1) (fun j => (hs j).2.1) hmod hh

private def cutEnergy (ν : Measure Circle) (ρ : Circle → ℝ) (c r : ℝ) : ℝ :=
  ∫ x, ∫ y, (ρ x - c) * (ρ y - c) * trimmed r (x,y) ∂ν ∂ν

private theorem cut_scaled (ν : Measure Circle) (ρ : Circle → ℝ)
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (r : ℝ) :
    let w z := (ρ z - c) / c / √M
    c ^ 2 * (∫ x, ∫ y, w x * w y * trimmed r (x,y) ∂ν ∂ν) = cutEnergy ν ρ c r / M := by
  dsimp only [cutEnergy]
  simp_rw [← integral_const_mul, ← integral_div]
  congr 1
  ext x
  congr 1
  ext y
  rw [div_mul_div_comm, Real.mul_self_sqrt hM, div_mul_div_comm]
  field_simp

private theorem cut_limit (hν : ν.real univ = 2 * π) (hn : 0 < n)
    (h0 : ∀ j x, 0 ≤ ρ j x) (hm : ∀ j, ∫ x, ρ j x ∂ν = n)
    (hS : ∀ j, Integrable (fun y => ρ j y * log (ρ j y)) ν)
    {T : ℕ → ℝ} (hMT : ∀ j, marginal ν n (ρ j) ≤ T j)
    (hscaled : ∀ k, Tendsto (fun j => circleModes ν (ρ j) k /
      (Real.sqrt (T j) : ℂ)) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    let c := (n : ℝ) / (2 * π)
    Tendsto (fun j => cutEnergy ν (ρ j) c r / T j) atTop (𝓝 0) := by
  let c := (n : ℝ) / (2 * π)
  let t j := √(T j)
  let w j z := (ρ j z - c) / c / t j
  have hc : 0 < c := by unfold c; positivity
  have hi (j) := Integrable.of_integral_ne_zero ((hm j).trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have hw (j) : Integrable (w j) ν := (((hi j).sub' (integrable_const c)).div_const _).div_const _
  have hs (j) := scaled_bound hν hn (h0 j) (hm j) (hS j) _ (hMT j)
  have hb (j) := (hs j).2.2.2
  have hz (j) : (∫ z, w j z ∂ν) = 0 := by
    unfold w
    rw [integral_div, (hs j).2.1, zero_div]
  have hmod (k) : Tendsto (fun j => circleModes ν (w j) k) atTop (𝓝 0) := by
    simp only [w, scaled_mode (hi _)]
    simpa only [zero_div] using (hscaled k).div_const (c : ℂ)
  have ht := (mixed_pair_limit ν hw hb hz hmod hw hb (continuous_trimmed hr)).const_mul (c^2)
  rw [mul_zero] at ht
  exact ht.congr fun j => cut_scaled ν (ρ j) hc ((hs j).1.trans (hMT j)) r

private def errorFactor (c A r : ℝ) := 16 * c * √r * A + 2 * (c * √r * (1 + 2 * A))

private theorem radius (c A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ 2 * errorFactor c A r < ε / 2 := by
  have h : Continuous (fun r => 2 * errorFactor c A r) := by
    unfold errorFactor
    fun_prop
  have ht : Tendsto (fun r => 2 * errorFactor c A r) (𝓝[>] 0) (𝓝 0) := by
    simpa [errorFactor] using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact (hp.and (ht.eventually (gt_mem_nhds (half_pos hε)))).exists

private theorem estimate {D E M T K ε : ℝ} (hT : 0 < T) (hM : M ≤ T) (hK : 0 ≤ K)
    (hk : 2 * K < ε / 2) (he : |D - E| ≤ 2 * (M * K)) (hs : dist (E / T) 0 < ε / 2) :
    dist (D / T) 0 < ε := by
  have h : dist (D / T) (E / T) < ε / 2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hT, div_lt_iff₀ hT]
    linarith only [he, mul_le_mul_of_nonneg_right hM hK, mul_lt_mul_of_pos_right hk hT]
  exact (dist_triangle _ (E / T) _).trans_lt (by linarith only [h, hs])

/-- If the fixed modes vanish both before and after division by the square
root of a positive entropy scale T, the logarithmic energy is little-o of T.
It suffices that T dominate the marginal relative entropy at each index. -/
theorem energy_over_entropy (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) {n : ℕ} (hn : 0 < n) {ρ : ℕ → Circle → ℝ}
    (hρ : ∀ j, Measurable (ρ j)) (h0 : ∀ j x, 0 ≤ ρ j x)
    (hm : ∀ j, ∫ x, ρ j x ∂ν = n) (hS : ∀ j, Integrable (fun y => ρ j y * log (ρ j y)) ν)
    {T : ℕ → ℝ} (hM : ∀ j, 0 < T j) (hMT : ∀ j, marginal ν n (ρ j) ≤ T j)
    (hraw : ∀ k, Tendsto (fun j => circleModes ν (ρ j) k) atTop (𝓝 0))
    (hscaled : ∀ k, Tendsto (fun j => circleModes ν (ρ j) k /
      (Real.sqrt (T j) : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun j => (∫ x, ρ j x * circlePotential ν (ρ j) x ∂ν) / T j) atTop (𝓝 0) := by
  let c := (n : ℝ) / (2 * π)
  have hc : 0 < c := by unfold c; positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r, hr, hr'⟩ := radius c (chordMass ν) hε
  have hk : 0 ≤ errorFactor c (chordMass ν) r := by
    have ha : 0 ≤ chordMass ν := chordMass_nonneg
    unfold errorFactor
    positivity
  have ht := cut_limit hν hn h0 hm hS hMT hscaled hr
  have hl := local_limit hν hn h0 hm hS hraw hr
  filter_upwards [hl, Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)] with j hj he
  have hi := Integrable.of_integral_ne_zero ((hm j).trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have hg : Integrable (fun x => phi c (ρ j x)) ν ∧
      (∫ x, phi c (ρ j x) ∂ν) = marginal ν n (ρ j) := marginal_integral ν hν hn (hm j) (hS j)
  have hb := energy_bound (hρ j) hi (h0 j) (hS j) hc hr hg.1 hj
  rw [hg.2] at hb
  exact estimate (hM j) (hMT j) hk hr' hb he

end Thermal.Stability
