/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateStatement

@[expose] public section

/-!
# Recovery for the entropy tail
-/

open Real

noncomputable section

namespace Thermal.Stability.Rate

/-- The critical linear prefactor still leaves a bounded scale on the positive axis. -/
private lemma recovery_bounds {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    0 < scale γ t ∧ scale γ t ≤ 2 := by
  unfold scale width
  split
  · exact ⟨exp_pos _, (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hγ) ht)).trans (by norm_num)⟩
  split
  · refine ⟨by positivity, ?_⟩
    rw [neg_div, exp_neg, mul_inv_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (t / 2)]
  exact ⟨exp_pos _, (exp_le_one_iff.mpr (by linarith)).trans (by norm_num)⟩

/-- A nonnegative shift can only increase the critical linear prefactor. -/
private lemma recovery_shift {γ t C : ℝ} (hC : 0 ≤ C) :
    width C * scale γ t ≤ scale γ (t + C) := by
  unfold scale width
  by_cases hγ : γ < 1 / 2
  · simp only [ite_eq_left hγ]
    rw [← exp_add, exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hγ.le hC]
  have h : exp (-(t + C) / 2) = exp (-C / 2) * exp (-t / 2) := by
    rw [← exp_add]
    congr 1
    ring
  simp only [ite_eq_right hγ, h]
  split
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact le_rfl

/-- Compare the loss directly with the scale, even when the loss vanishes. -/
private lemma recovery_ratio (γ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, δ * x * loss γ x ≤ scale γ x := by
  rcases lt_trichotomy γ (1 / 2) with h | h | h
  · refine ⟨1 / 2 - γ, sub_pos.mpr h, fun x => ?_⟩
    simp only [scale, loss, width, ite_eq_left h, ite_eq_left h.le]
    calc
      _ ≤ exp ((1 / 2 - γ) * x) * exp (-x / 2) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        linarith [add_one_le_exp ((1 / 2 - γ) * x)]
      _ = _ := by
        rw [← exp_add]
        congr 1
        ring
  · refine ⟨1, one_pos, fun x => ?_⟩
    simp only [scale, loss, ite_eq_right (not_lt.mpr h.ge), ite_eq_left h,
      ite_eq_left h.le, one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  · refine ⟨1, one_pos, fun x => ?_⟩
    simp only [scale, loss, ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne',
      ite_eq_right (not_le.mpr h), mul_zero]
    exact (exp_pos _).le

/-- Pass through the logarithm without an upper bound on the given gap. -/
private lemma recovery_log {k a g : ℝ} (hk : 0 < k) (ha : 0 < a) (ha' : a ≤ 2)
    (h : 1 + k * a ≤ exp g) : 0 < g ∧ k / (1 + k * 2) * a ≤ g := by
  have hpos : 0 < 1 + k * a := by positivity
  have hlog := (one_sub_inv_le_log_of_pos hpos).trans (log_le_log hpos h)
  rw [log_exp] at hlog
  have bound : k / (1 + k * 2) * a ≤ g := by
    rw [div_mul_eq_mul_div]
    calc
      _ ≤ k * a / (1 + k * a) :=
        div_le_div_of_nonneg_left (by positivity) hpos (by gcongr)
      _ = 1 - (1 + k * a)⁻¹ := by
        field_simp
        ring
      _ ≤ g := hlog
  exact ⟨lt_of_lt_of_le (by positivity) bound, bound⟩

/-- The fixed entropy shift and truncation loss preserve a positive fraction
of the unshifted tail for every sufficiently late threshold. -/
theorem recovery_proved : ∀ γ : ℝ, 0 < γ → γ < 1 → recovery γ := by
  intro γ hγ _ c C hc hC
  obtain ⟨δ, hδ, compare⟩ := recovery_ratio γ
  let k := c / 2 * width C
  have hk : 0 < k := mul_pos (by positivity) (exp_pos _)
  refine ⟨k / (1 + k * 2), C / (c / 2 * δ), by positivity, ?_⟩
  intro t g ht h
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  obtain ⟨ha, ha'⟩ := recovery_bounds hγ.le ht'
  apply recovery_log hk ha ha'
  have large : C ≤ c / 2 * δ * (t + C) := by
    rw [mul_comm (c / 2 * δ)]
    exact (div_le_iff₀ (by positivity)).mp (ht.trans (le_add_of_nonneg_right hC.le))
  have paid : C * loss γ (t + C) ≤ c / 2 * scale γ (t + C) := by
    have hl : 0 ≤ loss γ (t + C) := by
      unfold loss width
      split <;> positivity
    refine (mul_le_mul_of_nonneg_right large hl).trans ?_
    rw [mul_assoc (c / 2), mul_assoc (c / 2)]
    exact mul_le_mul_of_nonneg_left (compare (t + C)) (by positivity)
  have shift := mul_le_mul_of_nonneg_left (recovery_shift (γ := γ) (t := t) hC.le)
    (show 0 ≤ c / 2 by positivity)
  dsimp [k]
  linarith only [paid, shift, h]

end Thermal.Stability.Rate
