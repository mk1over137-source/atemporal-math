/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEntropyScale
public import Thermal.LeadingEntropyFrame
public import Thermal.LeadingEntropyAffinity

@[expose] public section

/-!
# Variation and energy bounds for a fully restored pair
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {a b : ℂ} {ρ σ : Circle → ℝ} {H K x : ℝ}

/-- Variation of an intensity from a two-pole fit, with the actual masses. -/
def pairDistance (ν : Measure Circle) (m : ℕ) (ρ : Circle → ℝ) (a b : ℂ) : ℝ :=
  ∫ z, |ρ z - pool m a b z| ∂ν

theorem pairDistance_nonneg (ν : Measure Circle) (m : ℕ) (ρ : Circle → ℝ) (a b : ℂ) :
    0 ≤ pairDistance ν m ρ a b := integral_nonneg fun _ => abs_nonneg _

private theorem pair_distance_square {d r s u v : ℝ} (hm : 0 < m)
    (hd : 0 ≤ d) (he : d ≤ r + s) (hr : r ^ 2 ≤ 4 * u) (hs : s ^ 2 ≤ 4 * m * v)
    (hu : u + v ≤ H) : d ^ 2 ≤ 8 * (m + 1 : ℝ) * H := by
  have hp : 0 ≤ u := by linarith only [sq_nonneg r, hr]
  have hq := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hs)
    (by positivity : 0 < 4 * (m : ℝ))
  have h₁ := pow_le_pow_left₀ hd he 2
  have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ (m + 1 : ℝ) by positivity)
  linarith only [h₁, h₂, hr, hs, sq_nonneg (r - s), mul_nonneg (Nat.cast_nonneg m) hp, hq]

variable [ν.IsHaarMeasure]

theorem pairDistance_bound (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (d : Profile ν ρ) (fit : pairFit ν m ρ a b H) :
    pairDistance ν m ρ a b ^ 2 ≤ 8 * (m + 1 : ℝ) * H := by
  obtain ⟨f, g, df, dg, hf, hg, he, hh⟩ := fit
  have hl := fit_pinsker hν Nat.one_pos ha df (by simpa using hf)
  have hr := fit_pinsker hν hm hb dg hg
  simp only [Nat.cast_one, one_mul, mul_one] at hl
  refine pair_distance_square hm (pairDistance_nonneg ν m ρ a b) ?_ hl hr hh
  have hA := (poissonP_continuous ha).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hB := (poissonP_continuous hb).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hσ := (pool_continuous m ha hb).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  have h₁ := (df.mass.sub' hA).abs
  have h₂ := (dg.mass.sub' (hB.const_mul (m : ℝ))).abs
  rw [← integral_add h₁ h₂]
  refine integral_mono_ae (d.mass.sub' hσ).abs (h₁.add h₂) ?_
  filter_upwards [he] with z hz
  rw [hz, pool_eq, add_sub_add_comm]
  exact abs_add_le _ _

theorem signed_cost_bound (d : Profile ν ρ) (e : Profile ν σ)
    (h : ∀ᵐ z ∂ν, |circlePotential ν ρ z - circlePotential ν σ z| ≤ K) :
    differenceEnergy ν ρ σ ≤ (∫ z, |ρ z - σ z| ∂ν) * K := by
  have hi := (d.pair_integrable d).sub' (d.pair_integrable e)
  have hj := (e.pair_integrable d).sub' (e.pair_integrable e)
  have he : differenceEnergy ν ρ σ =
      ∫ z, ρ z * circlePotential ν ρ z - ρ z * circlePotential ν σ z -
        (σ z * circlePotential ν ρ z - σ z * circlePotential ν σ z) ∂ν := by
    rw [integral_sub hi hj, integral_sub (d.pair_integrable d) (d.pair_integrable e),
      integral_sub (e.pair_integrable d) (e.pair_integrable e)]
    change _ = pairing ν ρ ρ - pairing ν ρ σ - (pairing ν σ ρ - pairing ν σ σ)
    rw [differenceEnergy, pairing_comm e d]
    ring
  rw [he, ← integral_mul_const]
  refine integral_mono_ae (hi.sub' hj) ((d.mass.sub' e.mass).abs.mul_const _) ?_
  filter_upwards [h] with z hz
  rw [← mul_sub, ← mul_sub, ← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

variable (hν : ν.real univ = 2 * π)
include hν

private theorem restored_marginal (hm : 0 < m) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (d : Profile ν ρ) (fit : pairFit ν m ρ a b H)
    (hc : ‖a + m * b‖ ≤ (m + 1 : ℝ) / 4 + 1 / 8)
    (ht : width x ^ 2 / 64 ≤ separation a b) :
    marginal ν (m + 1) ρ ≤ separateMarginal m a b + 4 * √(m : ℝ) * affinity ν a b +
      H + pairDistance ν m ρ a b * logPoolCost m x := by
  have hs := pool_continuous m ha hb
  have hp := pool_pos m ha hb
  have ds := profile_continuous ν hs fun z => (hp z).le
  have hr := reference_continuous hs hp d.mass
  have he := (abs_le.mp (marginal_test_diff (m + 1) d ds hr
    (centred_pool_log hm ha hb hc ht))).2
  rw [pairDistance]
  linarith only [he, (marginal_pool_bounds hν m ha hb).2, fit.entropy hm ha hb d]

private theorem restored_energy (hm : 0 < m) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hx : 0 ≤ x) (d : Profile ν ρ) (fit : pairFit ν m ρ a b H) (hH : H ≤ 1)
    (hc : ‖a + m * b‖ ≤ (m + 1 : ℝ) / 4 + 1 / 8)
    (ht : width x ^ 2 / 64 ≤ separation a b) :
    pairing ν ρ ρ ≤ pairing ν (pool m a b) (pool m a b) +
      pairDistance ν m ρ a b * (2 * ((m + 1 : ℝ) * (x + log 32768)) + fitCost ν m) := by
  have ds := profile_continuous ν (pool_continuous m ha hb) fun z => (pool_pos m ha hb z).le
  have hl := centred_pool_potential hν hm hx ha hb hc ht
  have he := (abs_le.mp (interaction_test_diff d ds hl)).2
  rw [pairDistance]
  linarith only [he, signed_cost_bound d ds (fit.potential hν hm ha hb hH)]

/-- Residual in the joint entropy estimate, before estimating its limit. -/
def restoredError (ν : Measure Circle) (m : ℕ) (γ x H e : ℝ) (a b : ℂ) : ℝ :=
  (1 + m * γ) * frameCorrection m a b - (x + log (separation a b)) +
    (1 - γ) * (4 * √(m : ℝ) * affinity ν a b + H) +
    e * (testCost m γ x + γ * fitCost ν m)

theorem entropy_of_returned_fit {γ : ℝ} {P : (Fin (m + 1) → Circle) → ℝ}
    (hm : 0 < m) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (d : admissible ν P ρ)
    (sub : deficit ν γ P ρ ≤ threshold (m + 1) γ)
    (fit : pairFit ν m ρ a b H) (hH : H ≤ 1)
    (ht : width x ^ 2 / 64 ≤ separation a b)
    (he : pairDistance ν m ρ a b ≤ (m + 1 : ℝ) / 4 + 1 / 8) :
    Stability.joint ν γ P ≤ x + offset (m + 1) γ +
      restoredError ν m γ x H (pairDistance ν m ρ a b) a b := by
  have dr := profile_of_law (Nat.succ_pos m) d.1
  have hc := (pool_centred_bound hν m ha hb dr d.2).trans he
  have h₁ := mul_le_mul_of_nonneg_left (restored_marginal hν hm ha hb dr fit hc ht)
    (sub_nonneg.mpr hg)
  have h₂ := mul_le_mul_of_nonneg_left (restored_energy hν hm ha hb hx dr fit hH hc ht) hγ
  have h₃ := separate_offset hν m hγ ha hb
  rw [deficit_eq ν γ (Nat.succ_pos _)] at sub
  unfold pairing at h₂ h₃
  rw [restoredError, testCost, frameCorrection]
  linarith only [h₁, h₂, h₃, sub]

end Thermal.Stability.Rate.Leading
