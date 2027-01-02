/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDefs

@[expose] public section

/-!
# The moving limit at the transition

The two coefficients below the transition each supply half the residue of the
coefficient above it. Factoring the prediction through the window then leaves
a continuous multiplier independent of the cutoff.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- Apply Gamma to a continuous argument that is positive at the transition. -/
private theorem gamma_at_half {f : ℝ → ℝ} (hf : ContinuousAt f (1 / 2))
    (hp : 0 < f (1 / 2)) : ContinuousAt (fun γ => Gamma (f γ)) (1 / 2) :=
  (Real.hasDerivAt_Gamma_of_pos hp).continuousAt.comp hf

/-- The constant pair in the denominator of the missing-label coefficient. -/
private theorem gamma_pair :
    Gamma (1 + 1 / 2) * Gamma (1 - 1 / 2) = π / 2 := by
  rw [add_comm, Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_assoc,
    Gamma_mul_Gamma_one_sub, mul_one_div, sin_pi_div_two, div_one]
  ring

/-- Removing the pole of Gamma at zero in the missing-label contribution. -/
theorem missing_residue (n : ℕ) :
    Tendsto (fun γ => (1 - 2 * γ) * missing n γ) (𝓝[≠] (1 / 2))
      (𝓝 (√((n : ℝ) - 1) / π)) := by
  by_cases hn : n = 0
  · subst n
    simp only [missing, Nat.cast_zero, div_zero, zero_mul, mul_zero,
      sqrt_eq_zero_of_nonpos (by norm_num : (0 : ℝ) - 1 ≤ 0), zero_div]
    exact tendsto_const_nhds
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let f := fun γ : ℝ => ((n : ℝ) - 1) ^ (1 - γ) / n *
    (Gamma (1 + n * γ) * Gamma (1 - 2 * γ + 1) /
      (Gamma (1 + γ) * Gamma (1 - γ) * Gamma (1 + ((n : ℝ) - 1 - 1) * γ)))
  have harg : 1 + ((n : ℝ) - 1 - 1) * (1 / 2) = n * (1 / 2 : ℝ) := by ring
  have hc : ContinuousAt f (1 / 2) := by
    unfold f
    refine ContinuousAt.mul ((ContinuousAt.rpow continuousAt_const (by fun_prop)
      (.inr (by norm_num))).div_const _) (ContinuousAt.div ?_ ?_ ?_)
    · exact (gamma_at_half (by fun_prop) (by positivity)).mul
        (gamma_at_half (by fun_prop) (by norm_num))
    · exact ((gamma_at_half (by fun_prop) (by norm_num)).mul
        (gamma_at_half (by fun_prop) (by norm_num))).mul
        (gamma_at_half (by fun_prop) (by rw [harg]; positivity))
    · change Gamma (1 + 1 / 2) * Gamma (1 - 1 / 2) *
        Gamma (1 + ((n : ℝ) - 1 - 1) * (1 / 2)) ≠ 0
      rw [gamma_pair, harg]
      exact (mul_pos (by positivity) (Gamma_pos_of_pos (by positivity))).ne'
  have hv : f (1 / 2) = √((n : ℝ) - 1) / π := by
    unfold f
    rw [gamma_pair, harg, add_comm 1 ((n : ℝ) * (1 / 2)),
      Gamma_add_one (by positivity : (n : ℝ) * (1 / 2) ≠ 0),
      show (1 : ℝ) - 2 * (1 / 2) + 1 = 1 by norm_num, Gamma_one,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sqrt_eq_rpow]
    have hg := (Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) * (1 / 2))).ne'
    field_simp
  rw [← hv]
  refine (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with γ hγ
  change γ ≠ 1 / 2 at hγ
  dsimp [f, missing]
  rw [Gamma_add_one (show 1 - 2 * γ ≠ 0 by exact fun h => hγ (by linarith))]
  ring

/-- Reflection turns the inverse cosine into another Gamma pole at the origin. -/
theorem extra_residue (n : ℕ) :
    Tendsto (fun γ => (1 - 2 * γ) * extra n γ) (𝓝[≠] (1 / 2))
      (𝓝 (√((n : ℝ) - 1) / π)) := by
  let f := fun γ : ℝ => ((n : ℝ) - 1) ^ γ *
    (Gamma (1 / 2 - γ + 1) * Gamma (1 - (1 / 2 - γ))) / π
  have hc : ContinuousAt f (1 / 2) := by
    unfold f
    refine ContinuousAt.div_const (ContinuousAt.mul (Real.continuousAt_const_rpow' (by norm_num))
      (ContinuousAt.mul ?_ ?_)) _
    · exact gamma_at_half (by fun_prop) (by norm_num)
    · exact gamma_at_half (by fun_prop) (by norm_num)
  have hv : f (1 / 2) = √((n : ℝ) - 1) / π := by simp [f, sqrt_eq_rpow]
  rw [← hv]
  refine (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with γ hγ
  change γ ≠ 1 / 2 at hγ
  dsimp [f, extra]
  rw [Gamma_add_one (sub_ne_zero.mpr hγ.symm), mul_assoc (1 / 2 - γ),
    Gamma_mul_Gamma_one_sub, show π * (1 / 2 - γ) = π / 2 - π * γ by ring,
    sin_pi_div_two_sub]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

/-- Both lower contributions together have the full transition residue. -/
theorem missing_add_extra_residue (n : ℕ) :
    Tendsto (fun γ => (1 - 2 * γ) * (missing n γ + extra n γ)) (𝓝[≠] (1 / 2))
      (𝓝 (2 * √((n : ℝ) - 1) / π)) := by
  simpa only [mul_add, two_mul, add_div] using (missing_residue n).add (extra_residue n)

/-- The pole of the symmetric beta quotient, expressed using regular arguments. -/
private theorem beta_recurrence {z : ℝ} (hz : z ≠ 0) :
    2 * Gamma (z + 1) ^ 2 / Gamma (2 * z + 1) = z * (Gamma z ^ 2 / Gamma (2 * z)) := by
  have h := mul_ne_zero two_ne_zero hz
  rw [Gamma_add_one hz, Gamma_add_one h,
    show 2 * (z * Gamma z) ^ 2 = 2 * z * (z * Gamma z ^ 2) by ring,
    mul_div_mul_left _ _ h, mul_div_assoc]

/-- The pole on the upper side has the same weight as the two lower poles combined. -/
theorem belt_residue (n : ℕ) :
    Tendsto (fun γ => (2 * γ - 1) * belt n γ) (𝓝[≠] (1 / 2))
      (𝓝 (2 * √((n : ℝ) - 1) / π)) := by
  let z := fun γ : ℝ => 1 - 1 / (2 * γ)
  let f := fun γ : ℝ => (2 * γ) * (2 * (1 - γ) * √((n : ℝ) - 1) / π) *
    (2 * Gamma (z γ + 1) ^ 2 / Gamma (2 * z γ + 1))
  have hz : z (1 / 2) = 0 := by norm_num [z]
  have hcz : ContinuousAt z (1 / 2) := by unfold z; fun_prop (disch := norm_num)
  have hc : ContinuousAt f (1 / 2) := by
    have hd : Gamma (2 * z (1 / 2) + 1) ≠ 0 := by rw [hz]; norm_num
    have hp : ContinuousAt (fun γ : ℝ =>
        (2 * γ) * (2 * (1 - γ) * √((n : ℝ) - 1) / π)) (1 / 2) := by fun_prop
    unfold f
    refine hp.mul (ContinuousAt.div ?_ ?_ hd)
    · exact continuousAt_const.mul
        ((gamma_at_half (hcz.add continuousAt_const) (by norm_num [hz])).pow 2)
    · exact gamma_at_half (by fun_prop) (by norm_num [hz])
  have hv : f (1 / 2) = 2 * √((n : ℝ) - 1) / π := by
    norm_num [f, hz]
    ring
  rw [← hv]
  refine (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with γ hγ hg
  change γ ≠ 1 / 2 at hγ
  change 0 < γ at hg
  have he : 2 * γ * z γ = 2 * γ - 1 := by
    unfold z
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]
  have hn : z γ ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact hγ (by linarith)
  dsimp only [f, belt]
  rw [beta_recurrence hn, ← he]
  unfold z
  ring

/-- The coefficient after removing the pole, with its common limit at equality. -/
private def amplitude (n : ℕ) (γ : ℝ) : ℝ :=
  if γ = 1 / 2 then 2 * √((n : ℝ) - 1) / π
  else if γ < 1 / 2 then (1 - 2 * γ) * (missing n γ + extra n γ)
  else (2 * γ - 1) * belt n γ

/-- Extend from a punctured neighborhood to include arbitrarily many exact hits. -/
private theorem amplitude_tendsto (n : ℕ) :
    Tendsto (amplitude n) (𝓝 (1 / 2)) (𝓝 (2 * √((n : ℝ) - 1) / π)) := by
  have hc : ContinuousAt (amplitude n) (1 / 2) := by
    rw [continuousAt_iff_punctured_nhds, show amplitude n (1 / 2) = _ from ite_eq_left rfl]
    refine ((missing_add_extra_residue n).if' (p := fun γ => γ < 1 / 2)
      (belt_residue n)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with γ hγ
    change γ ≠ 1 / 2 at hγ
    simp only [amplitude, ite_eq_right hγ]
  simpa only [show amplitude n (1 / 2) = _ from ite_eq_left rfl] using hc.tendsto

/-- Cancel the displacement before comparing the two exponential differences. -/
private theorem cancel_displacement {δ : ℝ} (h : δ ≠ 0) (a k d : ℝ) :
    δ * a * (k * (d / δ)) = a * d * k := by
  rw [mul_assoc δ, mul_left_comm δ, mul_left_comm δ, mul_div_cancel₀ _ h]
  ring

/-- Exact comparison before any division by the profile. This includes zero log width. -/
private theorem prediction_mul (n : ℕ) (γ t : ℝ) :
    prediction n γ t * (2 * √((n : ℝ) - 1) / π) = amplitude n γ * window n γ t := by
  dsimp only [prediction, profile, amplitude, window]
  rcases lt_trichotomy γ (1 / 2) with hl | he | hu
  · simp only [ite_eq_left hl, ite_eq_right hl.ne]
    have h : 2 * γ - 1 ≠ 0 := by linarith
    rw [← neg_sub (2 * γ) 1, neg_mul (2 * γ - 1), neg_mul ((2 * γ - 1) * _),
      cancel_displacement h]
    ring
  · simp only [ite_eq_left he, ite_eq_right (not_lt.mpr he.ge)]
    ring
  · simp only [ite_eq_right hu.ne', ite_eq_right hu.not_gt]
    have h : 2 * γ - 1 ≠ 0 := by linarith
    rw [cancel_displacement h]

/-- Limit for varying inverse temperature, including the logarithmic case. -/
theorem moving_of_compact (ν : Measure Circle) (n : ℕ) (hn : 2 ≤ n)
    (h : compactLimit ν n (1 / 4) (3 / 4)) : movingLimit ν n := by
  intro γ t _ hγ ht
  have hmem : ∀ᶠ i in atTop, γ i ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
    hγ.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  have hs (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop,
      0 < prediction n (γ i) (t i) ∧
      |sSup (gaps ν n (γ i) (t i)) / prediction n (γ i) (t i) - 1| < ε := by
    obtain ⟨T, hT⟩ := h ε hε
    filter_upwards [hmem, ht.eventually (eventually_ge_atTop T)] with i hi hi'
    exact (hT n hn le_rfl _ hi _ hi').2.2
  have hp : Tendsto (fun i => sSup (gaps ν n (γ i) (t i)) / prediction n (γ i) (t i))
      atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hs ε hε] with i hi
    rw [Real.dist_eq]
    exact hi.2
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hk : 2 * √((n : ℝ) - 1) / π ≠ 0 := by
    have := sub_pos.mpr hn'
    positivity
  have hm := hp.mul (((amplitude_tendsto n).comp hγ).div_const (2 * √((n : ℝ) - 1) / π))
  rw [div_self hk, one_mul] at hm
  refine hm.congr' ?_
  filter_upwards [hs 1 one_pos] with i hi
  have he := prediction_mul n (γ i) (t i)
  have hw : window n (γ i) (t i) ≠ 0 := by
    intro hw
    rw [hw, mul_zero] at he
    exact (mul_ne_zero hi.1.ne' hk) he
  dsimp only [Function.comp_apply]
  rw [← (div_eq_div_iff hw hk).mpr he, div_mul_div_cancel₀ hi.1.ne']

end Thermal.Stability.Rate.Leading
