/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionPairTest
public import Thermal.LeadingTransitionZero

@[expose] public section

/-!
# The double occupancy term at the moving transition
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

open Morris

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {x t γ : ℕ → ℝ}

private theorem first_normalizer : normalizer 1 (1 / 2) = 1 := by
  rw [normalizer, Nat.cast_one, mul_one, pow_one]
  exact div_self (Gamma_pos_of_pos (by norm_num)).ne'

private theorem pair_coeff (hν : ν.real univ = 2 * π) (l : ℕ) :
    ((l + 2).choose 2 : ℝ) * (added l (1 / 2) *
      (2 * (2 * (insertion 1 (1 / 2) * moment ν l (1 / 2) (1 / 2) 1)))) =
        √((l + 1 : ℕ) : ℝ) / π := by
  have hp := normalizer_pos l one_half_pos
  have hq := normalizer_pos (l + 1) one_half_pos
  have hu := normalizer_pos 2 one_half_pos
  have hm : 0 < ((l + 1 : ℕ) : ℝ) := by positivity
  have he : moment ν l (1 / 2) (1 / 2) 1 =
      normalizer (l + 1) (1 / 2) / normalizer l (1 / 2) :=
    (eq_div_iff hp.ne').mpr (by rw [mul_comm, normalizer_step ν hν one_half_pos])
  rw [added, insertion, first_normalizer, he, Nat.cast_choose_two,
    show ((l + 2 : ℕ) : ℝ) = ((l + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    add_sub_cancel_right, Real.rpow_sub hm, Real.rpow_one, Real.sqrt_eq_rpow]
  field_simp

theorem two_size (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Tendsto (fun k => sectorMass ν m 2 (γ k) (x k) (t k) / size (γ k) (x k))
      atTop (𝓝 (√(m : ℝ) / π)) := by
  obtain _ | l := m
  · exact absurd hm (lt_irrefl _)
  have hi := pair_integral_limit hν l (positive_frame hx ht) (negative_frame hx ht) hγ hx
  have hc := (added_continuous l one_half_pos).tendsto.comp hγ
  have hp := (((price_limit hx hγ).mul hc).mul hi).const_mul ((l + 2).choose 2 : ℝ)
  rw [one_mul, pair_coeff hν] at hp
  refine hp.congr' ?_
  filter_upwards [hx.eventually (eventually_ge_atTop 0), interior hγ] with k hk hu
  have he := two_integral hν l (poleAt_internal hk) hu.1 hu.2.le
    (measurableSet_ball (x := (1 : Circle)) (ε := t k))
  unfold sectorMass balancedW balancedPool
  unfold Cap.reference at he
  rw [he, Function.comp_apply, size]
  ring

end Thermal.Stability.Rate.Leading.Transition
