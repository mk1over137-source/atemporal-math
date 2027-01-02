/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialOffset

@[expose] public section

/-!
# Separate and pooled marginal entropies
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

variable {a b : ℂ} {ν : Measure Circle}

/-- The normalization in a component is retained even at zero mass. -/
theorem component_entropy [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (ha : ‖a‖ < 1) (c : ℝ) :
    (∫ z, (c * poissonP a z) * log (c * poissonP a z) ∂ν) =
      c * (log c - log (2 * π) - log (1 - ‖a‖ ^ 2)) := by
  by_cases hc : c = 0
  · simp [hc]
  have he (z : Circle) :
      (c * poissonP a z) * log (c * poissonP a z) =
        (c * (log c - log (2 * π))) * poissonP a z +
          (c / (2 * π)) * (K a z * log (K a z)) := by
    rw [log_mul hc (poissonP_pos ha z).ne', poissonP,
      log_mul (by positivity) (K_pos ha z).ne', log_inv]
    ring
  simp_rw [he]
  rw [integral_add ((poissonP_int ha).const_mul _)
    ((log_K_integrable ha (K_int ν ha)).const_mul _), integral_const_mul,
    integral_const_mul, poissonP_mass ν hν ha, kernel_entropy ν ha, hν]
  field_simp
  ring

/-- The expression before pooling is a sum of two ordinary entropy integrals. -/
theorem separateMarginal_eq [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    separateMarginal m a b =
      (∫ z, poissonP a z * log (poissonP a z) +
        (m * poissonP b z) * log (m * poissonP b z) ∂ν) -
        ((m + 1 : ℕ) : ℝ) * log (((m + 1 : ℕ) : ℝ) / (2 * π)) := by
  have h₁ := component_entropy hν ha 1
  simp only [one_mul, log_one] at h₁
  have h₂ : Continuous (fun z => m * poissonP b z) :=
    continuous_const.mul (poissonP_continuous hb)
  rw [integral_add (ent_integrable (poissonP_continuous ha)) (ent_integrable h₂),
    h₁, component_entropy hν hb, log_div (by positivity) two_pi_pos.ne',
    Nat.cast_add, Nat.cast_one, separateMarginal]
  ring

private theorem add_log_cost {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ p * log (p + q) - p * log p ∧
      p * log (p + q) - p * log p ≤ 2 * √(p * q) := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  have hr : √(p * (p + q)) ≤ p + √(p * q) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [sq_sqrt (mul_nonneg hp hq), mul_nonneg hp (sqrt_nonneg (p * q))]
  exact ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (log_le_log h (le_add_of_nonneg_right hq)) hp),
    by linarith only [hr, log_comparison h (add_pos_of_pos_of_nonneg h hq)]⟩

private theorem pooled_cost {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p + q) * log (p + q) - (p * log p + q * log q) ∈ Icc 0 (4 * √(p * q)) := by
  obtain ⟨hl, hr⟩ := add_log_cost hp hq
  obtain ⟨hl', hr'⟩ := add_log_cost hq hp
  rw [add_comm q p] at hl' hr'
  rw [mul_comm q p] at hr'
  constructor <;> linarith only [hl, hr, hl', hr']

/-- Pooling costs at most four times the geometric overlap of the two components.
The lower and upper estimates require neither centring nor equal widths. -/
theorem marginal_pool_bounds [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    marginal ν (m + 1) (pool m a b) - separateMarginal m a b ∈
      Icc 0 (4 * √(m : ℝ) * affinity ν a b) := by
  have hc : Continuous (fun z => m * poissonP b z) :=
    continuous_const.mul (poissonP_continuous hb)
  have hi : Integrable (fun z => poissonP a z * log (poissonP a z) +
      (m * poissonP b z) * log (m * poissonP b z)) ν :=
    (ent_integrable (poissonP_continuous ha)).add (ent_integrable hc)
  have hj := ent_integrable (μ := ν) (pool_continuous m ha hb)
  have hk : Integrable (fun z => √(poissonP a z * poissonP b z)) ν :=
    ((poissonP_continuous ha).mul (poissonP_continuous hb)).sqrt
      |>.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  rw [marginal, separateMarginal_eq hν m ha hb, sub_sub_sub_cancel_right,
    ← integral_sub hj hi]
  constructor
  · refine integral_nonneg fun z => ?_
    change 0 ≤ _
    rw [pool_eq]
    exact (pooled_cost (poissonP_pos ha z).le
      (mul_nonneg (Nat.cast_nonneg m) (poissonP_pos hb z).le)).1
  rw [affinity, ← integral_const_mul]
  refine integral_mono (hj.sub' hi) (hk.const_mul _) fun z => ?_
  rw [pool_eq]
  have ht := (pooled_cost (poissonP_pos ha z).le
      (mul_nonneg (Nat.cast_nonneg m) (poissonP_pos hb z).le)).2
  rw [mul_left_comm _ (m : ℝ), sqrt_mul (Nat.cast_nonneg m), ← mul_assoc] at ht
  exact ht

end Thermal.Stability.Rate.Leading
