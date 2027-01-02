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
# Exact mass in the radial overlap integral

For fixed inner and outer cutoffs the singular power at the transition
becomes an inverse integral. The limiting constants here belong to this
single integral. The supremum over laws is a separate question.
-/

open MeasureTheory Real Filter Topology

noncomputable section

namespace Thermal.Stability.Rate

/-- The truncated one-dimensional integral, oriented for all real x. -/
def overlap (γ a b x : ℝ) : ℝ :=
  width x * ∫ w in a * width x..b, w ^ (2 * γ - 2)

/-- Limit after dividing the single integral by the tail comparison function. -/
def overlapLimit (γ a b : ℝ) : ℝ :=
  if γ < 1 / 2 then a ^ (2 * γ - 1) / (1 - 2 * γ)
  else if γ = 1 / 2 then 1 / 2
  else b ^ (2 * γ - 1) / (2 * γ - 1)

variable {a b γ : ℝ}

private theorem lower_power (ha : 0 < a) (γ x : ℝ) :
    width x * (a * width x) ^ (2 * γ - 1) = a ^ (2 * γ - 1) * exp (-γ * x) := by
  unfold width
  rw [mul_rpow ha.le (exp_pos _).le, ← exp_mul, mul_left_comm, ← exp_add]
  congr 2
  ring

theorem overlap_power (ha : 0 < a) (hb : 0 < b) (hg : γ ≠ 1 / 2) (x : ℝ) :
    overlap γ a b x =
      (b ^ (2 * γ - 1) * width x - a ^ (2 * γ - 1) * exp (-γ * x)) / (2 * γ - 1) := by
  have h : 0 < a * width x := mul_pos ha (exp_pos _)
  have hr : 2 * γ - 2 ≠ -1 := by intro he; apply hg; linarith only [he]
  have hi : (0 : ℝ) ∉ Set.uIcc (a * width x) b := fun hz => (lt_min h hb).not_ge hz.1
  rw [overlap, integral_rpow (Or.inr ⟨hr, hi⟩),
    show 2 * γ - 2 + 1 = 2 * γ - 1 by ring, ← mul_div_assoc, mul_sub, lower_power ha]
  ring

theorem overlap_critical (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    overlap (1 / 2) a b x = width x * (x / 2 + log (b / a)) := by
  have h := mul_pos ha (show 0 < width x from exp_pos _)
  unfold overlap
  simp_rw [show 2 * (1 / 2 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  rw [integral_inv_of_pos h hb, log_div hb.ne' h.ne', log_mul ha.ne' (show 0 < width x from exp_pos _).ne',
    log_div hb.ne' ha.ne']
  unfold width
  rw [log_exp]
  ring

private theorem decays {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => exp (-(c * x))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)

private theorem below_limit (ha : 0 < a) (hb : 0 < b) (hg : γ < 1 / 2) :
    Tendsto (fun x => overlap γ a b x / scale γ x) atTop
      (𝓝 (a ^ (2 * γ - 1) / (1 - 2 * γ))) := by
  have ht := (decays (sub_pos.mpr hg)).const_mul (b ^ (2 * γ - 1))
  have hu := (ht.sub_const (a ^ (2 * γ - 1))).div_const (2 * γ - 1)
  rw [mul_zero, zero_sub, neg_div, ← div_neg, neg_sub] at hu
  apply hu.congr'
  refine .of_forall fun x => ?_
  dsimp only
  have he : exp (-((1 / 2 - γ) * x)) = width x / exp (-γ * x) := by
    rw [width, ← exp_sub]
    congr 1
    ring
  rw [overlap_power ha hb hg.ne x, scale, ite_eq_left hg, he]
  have hd : 2 * γ - 1 ≠ 0 := by linarith only [hg]
  field_simp

private theorem above_limit (ha : 0 < a) (hb : 0 < b) (hg : 1 / 2 < γ) :
    Tendsto (fun x => overlap γ a b x / scale γ x) atTop
      (𝓝 (b ^ (2 * γ - 1) / (2 * γ - 1))) := by
  have ht := (decays (sub_pos.mpr hg)).const_mul (a ^ (2 * γ - 1))
  have hu := (ht.const_sub (b ^ (2 * γ - 1))).div_const (2 * γ - 1)
  rw [mul_zero, sub_zero] at hu
  apply hu.congr'
  refine .of_forall fun x => ?_
  dsimp only
  have he : exp (-((γ - 1 / 2) * x)) = exp (-γ * x) / width x := by
    rw [width, ← exp_sub]
    congr 1
    ring
  rw [overlap_power ha hb hg.ne' x, scale, ite_eq_right hg.not_gt, ite_eq_right hg.ne', he]
  have hd : 2 * γ - 1 ≠ 0 := by linarith only [hg]
  have hw : 0 < width x := exp_pos _
  field_simp

private theorem critical_limit (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x => overlap (1 / 2) a b x / scale (1 / 2) x) atTop (𝓝 (1 / 2)) := by
  have ht : Tendsto (fun x : ℝ => 1 + x) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  have hu := ((ht.inv_tendsto_atTop).const_mul (log (b / a) - 1 / 2)).const_add (1 / 2)
  rw [mul_zero, add_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change 1 / 2 + (log (b / a) - 1 / 2) * (1 + x)⁻¹ = _
  rw [overlap_critical ha hb x, scale, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  have hw : 0 < width x := exp_pos _
  field_simp
  ring

/-- Exact pointwise limit in γ for the overlap integral. No uniformity at
the transition is asserted. The middle coefficient is independent of a,b. -/
theorem overlap_limit (ha : 0 < a) (hb : 0 < b) (γ : ℝ) :
    0 < overlapLimit γ a b ∧
      Tendsto (fun x => overlap γ a b x / scale γ x) atTop (𝓝 (overlapLimit γ a b)) := by
  unfold overlapLimit
  split
  next hg => exact ⟨div_pos (rpow_pos_of_pos ha _) (by linarith), below_limit ha hb hg⟩
  next hg =>
    split
    next he =>
      subst γ
      exact ⟨by norm_num, critical_limit ha hb⟩
    next he =>
      have h := lt_of_le_of_ne (le_of_not_gt hg) (Ne.symm he)
      exact ⟨div_pos (rpow_pos_of_pos hb _) (by linarith), above_limit ha hb h⟩

theorem overlap_bounds (ha : 0 < a) (hb : 0 < b) (γ : ℝ) :
    ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, T ≤ x →
      c * scale γ x ≤ overlap γ a b x ∧ overlap γ a b x ≤ C * scale γ x := by
  obtain ⟨hl, ht⟩ := overlap_limit ha hb γ
  have hlo := ht.eventually_const_lt (show overlapLimit γ a b / 2 < _ by linarith)
  have hhi := ht.eventually_lt_const (show _ < 2 * overlapLimit γ a b by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hlo.and hhi).and (eventually_ge_atTop (0 : ℝ)))
  refine ⟨_, _, T, half_pos hl, mul_pos two_pos hl, ?_⟩
  intro x hx
  obtain ⟨⟨h, h'⟩, h0⟩ := hT x hx
  have hs : 0 < scale γ x := by
    unfold scale width
    split
    · positivity
    split <;> positivity
  exact ⟨(le_div_iff₀ hs).mp h.le, (div_le_iff₀ hs).mp h'.le⟩

/-- An exact check against a temperature-uniform interpretation of the
fixed-parameter limit. For x,s positive and γ = 1/2 ± s/x, the ratio to
the respective off-critical coefficient is 1 - exp (-s). -/
theorem overlap_transition {s x : ℝ} (hx : 0 < x) (hs : 0 < s) :
    overlap (1 / 2 + s / x) 1 1 x / scale (1 / 2 + s / x) x =
      (1 - exp (-s)) * (x / (2 * s)) ∧
    overlap (1 / 2 - s / x) 1 1 x / scale (1 / 2 - s / x) x =
      (1 - exp (-s)) * (x / (2 * s)) := by
  have h : 0 < s / x := div_pos hs hx
  have ha : 1 / 2 < 1 / 2 + s / x := lt_add_of_pos_right _ h
  have hb : 1 / 2 - s / x < 1 / 2 := sub_lt_self _ h
  have hw : 0 < width x := exp_pos _
  constructor
  · have he : exp (-(1 / 2 + s / x) * x) = width x * exp (-s) := by
      rw [width, ← exp_add]
      congr 1
      field_simp
      ring
    rw [overlap_power one_pos one_pos ha.ne', scale, ite_eq_right ha.not_gt,
      ite_eq_right ha.ne', Real.one_rpow, he]
    field_simp
    ring
  · have he : width x = exp (-(1 / 2 - s / x) * x) * exp (-s) := by
      rw [width, ← exp_add]
      congr 1
      field_simp
      ring
    rw [overlap_power one_pos one_pos hb.ne, scale, ite_eq_left hb, Real.one_rpow, he]
    field_simp
    ring

end Thermal.Stability.Rate
