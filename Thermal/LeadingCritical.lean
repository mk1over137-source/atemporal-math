/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCriticalBudget
public import Thermal.LeadingCriticalCores
public import Thermal.LeadingCriticalSupply

@[expose] public section

/-!
# No uniform multiple near the critical parameter

For a fixed particle count the projection bound gives a single entropy
shift. The depth needed for the exceptional mass to be negligible may
depend on the parameter and the prescribed gain.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ k x B : ℝ}

private theorem centre_selected (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hγ : 0 < γ) (hg : γ ≤ 1) (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hs : (capCost m + k) * (scale γ x * x) ≤ 1)
    (he : aboveCore ν m γ (poleAt_internal hx)
      (exp (-threshold (m + 1) γ) * ((capCost m + k) * scale γ x)))
    (budget : ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → marginal ν (m + 1) ρ ≤ Stability.joint ν γ P + B) :
    ∃ (Q : (Fin (m + 1) → Circle) → ℝ) (w : Circle → ℝ), admissible ν Q w ∧
      x - trialCost ν (m + 1) 1 B ≤ Stability.joint ν γ Q ∧
      1 + k * scale γ x ≤ exp (threshold (m + 1) γ - deficit ν γ Q w) := by
  obtain ⟨P, ρ, r, d, hr, hr', ht, h, gain⟩ := selected_trial hν hm hγ hg hk hx he
  have hn := Nat.succ_pos m
  let _ := Weighted.haar_nullSingleton ν
  obtain ⟨u, hu, hu'⟩ := exists_density_center (d.density_integrable hn) d.h0
  obtain ⟨e, hd⟩ := d.move hn γ hu
  refine ⟨_, _, ⟨e, (moved_moment hu ρ ν).trans hu'⟩, ?_, by rwa [hd]⟩
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  have hw : 1 - ‖poleAt x‖ ≤ width x := by rw [poleAt_norm hx]; linarith
  have h₁ := h.moved_entropy hu ha hb (Or.inl ⟨rfl, hw⟩) hr hr' (profile_of_law hn e)
  have h₂ := budget _ _ e
  unfold marginal at h₂
  have h₃ := mul_le_mul_of_nonneg_right ht hx
  have h₄ := le_abs_self (B + ((m + 1 : ℕ) : ℝ) * log (((m + 1 : ℕ) : ℝ) / (2 * π)) +
    (3 + (1 + 1) * log 4) * ν.real univ + log 4)
  unfold trialCost
  linarith only [h₁, h₂, h₃, h₄, hs]

private theorem shift_scale (γ x : ℝ) (hb : 0 ≤ B) :
    scale γ (x - B) ≤ exp (B / 2) * scale γ x := by
  have hw : width (x - B) = exp (B / 2) * width x := by
    rw [width, width, ← exp_add]
    congr 1
    ring
  by_cases h : γ < 1 / 2
  · rw [scale, scale, ite_eq_left h, ite_eq_left h, ← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h.le hb]
  rw [scale, scale, ite_eq_right h, ite_eq_right h, hw]
  split
  · rw [mul_left_comm (exp _)]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (exp_pos _).le (exp_pos _).le)
  exact le_rfl

private theorem log_gain {s g : ℝ} (hs : 0 < s) (hl : s < 1) (h : 1 + s ≤ exp g) :
    s / 2 < g := by
  have hp : 0 < 1 + s := by positivity
  have hg := (one_sub_inv_le_log_of_pos hp).trans (log_le_log hp h)
  rw [log_exp] at hg
  calc
    _ < s / (1 + s) := div_lt_div_of_pos_left hs hp (by linarith)
    _ = 1 - (1 + s)⁻¹ := by field_simp; ring
    _ ≤ g := hg

/-- No single multiple of the three orders even with temperature-dependent onset. -/
theorem critical_obstruction (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ γ : ℝ in 𝓝[≠] (1 / 2), γ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ C * scale γ t < sSup (gaps ν n γ t) := by
  obtain _ | m := n
  · omega
  have hm : 0 < m := by omega
  obtain ⟨B, budget⟩ := marginal_budget_uniform ν (Nat.succ_pos m)
  let D := trialCost ν (m + 1) 1 B
  have hd : 0 ≤ D := zero_le_one.trans (le_add_of_nonneg_right (abs_nonneg _))
  let k := 2 * C * exp (D / 2)
  have hk : 0 < k := by unfold k; positivity
  filter_upwards [near_surplus hν hm (capCost m + k)] with γ h
  obtain ⟨hγ, h⟩ := h
  refine ⟨hγ, fun T => ?_⟩
  have hs := (scale_decay hγ.1).const_mul (capCost m + k)
  rw [mul_zero] at hs
  obtain ⟨x, ⟨hx, he⟩, hsmall, hlarge, ht⟩ := (h.and ((hs.eventually_lt_const zero_lt_one).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop (T + D))))).exists
  obtain ⟨P, ρ, ha, hj, hg⟩ := centre_selected hν hm hγ.1 hγ.2.le hk.le hx hsmall.le he
    (budget γ ⟨hγ.1.le, hγ.2.le⟩)
  have hp := scale_positive γ hx
  have hl : k * scale γ x < 1 := by
    apply lt_of_le_of_lt _ hsmall
    have hle : k ≤ capCost m + k := le_add_of_nonneg_left (zero_le_two.trans (capCost_two m))
    exact mul_le_mul hle (le_mul_of_one_le_right hp.le hlarge) hp.le (hk.le.trans hle)
  have hgap := log_gain (mul_pos hk hp) hl hg
  refine ⟨x - D, le_sub_iff_add_le.mpr ht, ?_⟩
  have hm' : C * scale γ (x - D) ≤ k * scale γ x / 2 := by
    refine (mul_le_mul_of_nonneg_left (shift_scale γ x hd) hc.le).trans_eq ?_
    unfold k
    ring
  exact (hm'.trans_lt hgap).trans_le
    (le_csSup (gaps_bounded hν (Nat.succ_pos m) hγ.1 hγ.2 (x - D))
      ⟨P, ρ, ha, hj, (half_pos (mul_pos hk hp)).trans hgap, rfl⟩)

end Thermal.Stability.Rate.Leading
