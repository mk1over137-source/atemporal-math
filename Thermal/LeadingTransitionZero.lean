/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionSum
public import Thermal.LeadingCapBelow

@[expose] public section

/-!
# The missing-singleton term at the moving transition
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

open Morris

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {x t γ : ℕ → ℝ}

/-- The shared angular normalization in the transported coordinates. -/
def size (g x : ℝ) := exp (-g * x) * area g (width x) π

theorem size_pos (g x : ℝ) : 0 < size g x :=
  mul_pos (exp_pos _) (area_pos _ (exp_pos _))

theorem profile_size (hm : 0 < m) (hγ : Tendsto γ atTop (𝓝 (1 / 2)))
    (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => profile (m + 1) (γ k) (x k) / size (γ k) (x k))
      atTop (𝓝 (2 * (√(m : ℝ) / π))) := by
  have hn : 2 ≤ m + 1 := by omega
  have hs := ((matchedSlope_continuous hn one_half_pos.le).tendsto.comp hγ).const_mul 2
  have hh := hs.div (area_core hγ hx) one_ne_zero
  have he : matchedSlope (m + 1) (1 / 2) = √(m : ℝ) / π := by simp [matchedSlope]
  rw [div_one, he] at hh
  refine hh.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with k hk
  have hc := core_pos (γ k) hk
  have hp := area_pos (γ k) (show 0 < width (x k) from exp_pos _)
  rw [Pi.div_apply, Function.comp_apply, profile_core, size]
  field_simp

private theorem zero_coeff (m : ℕ) :
    absent m (1 / 2) * (((m + 1 : ℕ) : ℝ) * (2 * (insertion m (1 / 2) * 1))) =
      √(m : ℝ) / π := by
  have hp := normalizer_pos m one_half_pos
  have hq := normalizer_pos (m + 1) one_half_pos
  rw [absent, insertion, Real.sqrt_eq_rpow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Nat.cast_add, Nat.cast_one]
  field_simp

theorem zero_size (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Tendsto (fun k => sectorMass ν m 0 (γ k) (x k) (t k) / size (γ k) (x k))
      atTop (𝓝 (√(m : ℝ) / π)) := by
  have hi := singular_limit hν (negative_frame hx ht) hγ hx (show 0 ≤ (m : ℝ)⁻¹ by positivity)
    (constant_test _ _ (m + 1))
  have hc := (absent_continuous hm one_half_pos).tendsto.comp hγ
  have hp := ((price_limit hx hγ).mul hc).mul hi
  rw [one_mul, zero_coeff] at hp
  refine hp.congr' ?_
  filter_upwards [hx.eventually (eventually_ge_atTop 0), interior hγ] with k hk hu
  have he := zero_integral hν (poleAt_internal hk) hm hu.1
    (measurableSet_ball (x := (1 : Circle)) (ε := t k))
  unfold sectorMass balancedW balancedPool
  unfold Cap.reference at he
  rw [he, Function.comp_apply, size]
  simp_rw [mul_one]
  ring

theorem crowded_size (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Tendsto (fun k => crowdedMass ν m (γ k) (x k) (t k) / size (γ k) (x k))
      atTop (𝓝 0) := by
  have hc := (crowded_limit hν hm one_half_pos le_rfl hγ hx ht).mul (area_inv hγ hx)
  rw [mul_zero] at hc
  refine hc.congr' ?_
  filter_upwards with k
  rw [size, ← div_div, div_eq_mul_inv _ (area _ _ _)]

end Thermal.Stability.Rate.Leading.Transition
