/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialTangent
public import Thermal.LeadingBalanced

@[expose] public section

/-!
# Centring a trial while retaining the exact entropy offset
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius
open scoped ComplexConjugate

variable {m : ℕ} {ν : Measure Circle} {ρ : Circle → ℝ}
  {P : (Fin (m + 1) → Circle) → ℝ} {γ x : ℝ} {u a b : ℂ}

/-- Full multiplier of the first-order error in the tangent inequalities. -/
def testCost (m : ℕ) (γ x : ℝ) : ℝ :=
  (1 - γ) * logPoolCost m x + γ * (2 * ((m + 1 : ℝ) * (x + log 32768)))

theorem pool_move (m : ℕ) (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    movedDensity hu (pool m a b) = pool m (pole u a) (pole u b) := by
  have h := poissonP_move hu ha 1
  simp only [one_mul] at h
  funext z
  rw [pool_eq, ← congrFun h z, ← congrFun (poissonP_move hu hb m) z]
  simp only [movedDensity, pool_eq, add_div]

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)

include hν

theorem pool_centred_bound (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (d : Profile ν ρ) (hc : (∫ z, ρ z • (z : ℂ) ∂ν) = 0) :
    ‖a + m * b‖ ≤ ∫ z, |ρ z - pool m a b z| ∂ν := by
  have ds := profile_continuous ν (pool_continuous m ha hb) fun z => (pool_pos m ha hb z).le
  have h := first_diff d ds
  rwa [hc, pool_first hν m ha hb, zero_sub, norm_neg, Complex.norm_conj] at h

private theorem trial_marginal (hm : 0 < m) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (d : CircleData ν P ρ) (hc : ‖a + m * b‖ ≤ (m + 1 : ℝ) / 4 + 1 / 8)
    (ht : width x ^ 2 / 64 ≤ separation a b) :
    separateMarginal m a b - (∫ z, |ρ z - pool m a b z| ∂ν) * logPoolCost m x ≤
      marginal ν (m + 1) ρ := by
  have dr := profile_of_law (Nat.succ_pos _) d
  have hs := pool_continuous m ha hb
  have hp := pool_pos m ha hb
  have ds := profile_continuous ν hs fun z => (hp z).le
  have hr := reference_continuous hs hp dr.mass
  have he : (∫ z, ρ z ∂ν) = ∫ z, pool m a b z ∂ν := by
    rw [d.mass_eq, pool_mass hν m ha hb, Nat.cast_add, Nat.cast_one]
  have hl := centred_pool_log hm ha hb hc ht
  have h := (abs_le.mp (marginal_test_diff (m + 1) dr ds hr hl)).1
  have hk : 0 ≤ marginal ν (m + 1) (pool m a b) - separateMarginal m a b :=
    (marginal_pool_bounds hν m ha hb).1
  linarith only [h, hk, hr.nonneg dr ds.mass he]

private theorem trial_energy (hm : 0 < m) (hx : 0 ≤ x) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (dr : Profile ν ρ) (hc : ‖a + m * b‖ ≤ (m + 1 : ℝ) / 4 + 1 / 8)
    (ht : width x ^ 2 / 64 ≤ separation a b) :
    pairing ν (pool m a b) (pool m a b) -
      (∫ z, |ρ z - pool m a b z| ∂ν) * (2 * ((m + 1 : ℝ) * (x + log 32768))) ≤
      pairing ν ρ ρ := by
  have ds := profile_continuous ν (pool_continuous m ha hb) fun z => (pool_pos m ha hb z).le
  have hl := centred_pool_potential hν hm hx ha hb hc ht
  have h := (abs_le.mp (interaction_test_diff dr ds hl)).1
  linarith only [h, differenceEnergy_nonneg dr ds]

/-- The gap term on the right can subsequently be estimated by the upper bound. -/
theorem joint_gap_lower (hm : 0 < m) (hx : 0 ≤ x) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (d : admissible ν P ρ)
    (ht : width x ^ 2 / 64 ≤ separation a b)
    (he : (∫ z, |ρ z - pool m a b z| ∂ν) ≤ (m + 1 : ℝ) / 4 + 1 / 8) :
    offset (m + 1) γ - log (separation a b) -
      (∫ z, |ρ z - pool m a b z| ∂ν) * testCost m γ x ≤
      Stability.joint ν γ P + (threshold (m + 1) γ - deficit ν γ P ρ) := by
  have dr := profile_of_law (Nat.succ_pos _) d.1
  have hc := (pool_centred_bound hν m ha hb dr d.2).trans he
  have h₁ := mul_le_mul_of_nonneg_left (trial_marginal hν hm ha hb d.1 hc ht)
    (sub_nonneg.mpr hg)
  have h₂ := mul_le_mul_of_nonneg_left (trial_energy hν hm hx ha hb dr hc ht) hγ
  have hp : 0 ≤ poleConstant m - ((m : ℝ) - 1) * log (1 - ‖b‖ ^ 2) -
      2 * log ‖1 - a * conj b‖ := by linarith only [poleConstant_bound hm ha hb]
  have h₃ := mul_nonneg (by positivity : 0 ≤ 1 + m * γ) hp
  rw [testCost, deficit_eq ν γ (Nat.succ_pos _)]
  unfold pairing at h₂
  have h₄ := separate_offset hν m hγ ha hb
  unfold pairing at h₄
  linarith only [h₁, h₂, h₃, h₄]

omit hν in
theorem balanced_separation (hx : 0 ≤ x) :
    width x ^ 2 / 64 ≤ separation (poleAt x) (-poleAt x) := by
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  apply fitted_separation (d := width x) (exp_pos _)
    (exp_le_one_iff.mpr (by linarith only [hx])) ha hb
  · rw [show -south (width x) = poleAt x by simp only [south, neg_neg, poleAt],
      pole_self, norm_zero]
    norm_num
  · rw [show south (width x) = -poleAt x by rfl, pole_self, norm_zero]
    norm_num

/-- Transfer the lower bound to a centred law, transporting the pool as well.
The trial before the move only needs to be near its nominal intensity. -/
theorem centre_trial (hm : 0 < m) (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (d : CircleData ν P ρ)
    (he : (∫ z, |ρ z - balancedPool m x z| ∂ν) ≤ (m + 1 : ℝ) / 4 + 1 / 8) :
    ∃ (Q : (Fin (m + 1) → Circle) → ℝ) (w : Circle → ℝ),
      admissible ν Q w ∧ deficit ν γ Q w = deficit ν γ P ρ ∧
      offset (m + 1) γ - log (separation (poleAt x) (-poleAt x)) -
        (∫ z, |ρ z - balancedPool m x z| ∂ν) * testCost m γ x ≤
        Stability.joint ν γ Q + (threshold (m + 1) γ - deficit ν γ Q w) := by
  let _ := Weighted.haar_nullSingleton ν
  obtain ⟨u, hu, hu'⟩ := exists_density_center (d.density_integrable (Nat.succ_pos _)) d.h0
  obtain ⟨e, hd⟩ := d.move (Nat.succ_pos _) γ hu
  have hh : admissible ν (movedJoint hu P) (movedDensity hu ρ) :=
    ⟨e, (moved_moment hu ρ ν).trans hu'⟩
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  have hs := separation_shift hu ha hb
  have ht := (balanced_separation hx).trans_eq hs.symm
  have hf := moved_distance ν hu d.hρ (pool_continuous m ha hb).measurable
  rw [pool_move m hu ha hb] at hf
  have h := joint_gap_lower hν hm hx (pole_inside hu ha) (pole_inside hu hb)
    hγ hg hh ht (hf.trans_le he)
  rw [hs, hf] at h
  exact ⟨_, _, hh, hd, h⟩

omit hν in
/-- The invariant depth and the prescribed logarithmic width agree to a vanishing
additive error. The ratio remains regular as both balanced radii tend to one. -/
theorem balanced_log_depth :
    Tendsto (fun x => x + log (separation (poleAt x) (-poleAt x))) atTop (𝓝 0) := by
  let R (d : ℝ) := (2 - d) / (1 + (1 - d) ^ 2)
  have hr : ContinuousAt R 0 := by unfold R; fun_prop (disch := norm_num)
  have hr₀ : R 0 = 1 := by norm_num [R]
  have h := ((hr.tendsto.comp width_zero).log (by rw [hr₀]; exact one_ne_zero)).const_mul 2
  rw [hr₀, log_one, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hd : 0 < width x := exp_pos _
  have hu : width x ≤ 1 := exp_le_one_iff.mpr (by linarith only [hx])
  have hp : 0 < R (width x) :=
    div_pos (by linarith only [hu]) (by positivity)
  have he : separation (poleAt x) (-poleAt x) = width x ^ 2 * R (width x) ^ 2 := by
    rw [separation, pole_opposite, norm_neg, poleAt_norm hx]
    unfold R
    rw [div_pow]
    ring
  dsimp only [Function.comp_apply]
  rw [he, log_mul (by positivity) (by positivity), log_pow, log_pow,
    show log (width x) = -x / 2 by rw [width, log_exp]]
  push_cast
  ring

end Thermal.Stability.Rate.Leading
