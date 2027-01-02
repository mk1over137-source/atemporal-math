/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTiltedEvent

@[expose] public section

/-!
# The price at exponent one and at a fixed exponent above half
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {b : ℝ}

theorem nominal_left (x : ℝ) : -south (width x) = poleAt x := neg_neg _

theorem fixed_cap_price (hν : ν.real univ = 2 * π) (m : ℕ)
    (hb : 1 / 2 < b) (hb' : b ≤ 1) :
    ∃ C > (0 : ℝ), ∀ᶠ x in atTop, ∀ t ∈ Icc (3 / 4 : ℝ) (5 / 4),
      (∫ y in badCount (m + 1) (Metric.ball (1 : Circle) t),
        weight ν b (balancedPool m x) (balancedPool m x) y ∂configBase ν (m + 1)) ≤ C * width x := by
  obtain ⟨C, hC, hc⟩ := exceptional_cap hν m (by linarith only [hb] : 0 ≤ b) hb' zero_le_one
  refine ⟨C * 2, by positivity, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 0] with x hx hn
  rintro t ⟨ht, ht'⟩
  have hd : 0 < width x := exp_pos _
  have ha := poleAt_internal hn
  have hs : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  have hl : ‖pole (-south (width x)) (poleAt x)‖ ≤ 1 / 2 := by
    rw [nominal_left, pole_self, norm_zero]
    norm_num
  have hr : ‖pole (south (width x)) (-poleAt x)‖ ≤ 1 / 2 := by
    change ‖pole (-poleAt x) (-poleAt x)‖ ≤ _
    rw [pole_self, norm_zero]
    norm_num
  have d := balanced_profile ν m hn
  have h := hx t ht ht' _ _ ha hs hl hr _ d.nn d.meas d.mass (balancedPool_mass hν m hn)
    (fun _ => 0) (width x) (fun _ => le_rfl) (integrable_const _) (by simpa using hd.le)
    (ae_of_all _ fun z => by simp [balancedPool])
  rw [scale, ite_eq_right hb.not_gt, ite_eq_right hb.ne', ← rpow_add hd, add_sub_cancel,
    rpow_one, ← two_mul, ← mul_assoc] at h
  exact h

theorem unit_cap_price (hν : ν.real univ = 2 * π) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ x in atTop, ∀ t ∈ Icc (3 / 4 : ℝ) (5 / 4),
      unitMass ν m x (badCount (m + 1) (Metric.ball (1 : Circle) t)) ≤ C * width x := by
  obtain ⟨C, hC, hc⟩ := fixed_cap_price hν m (by norm_num : (1 : ℝ) / 2 < 1) le_rfl
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with x hx
  intro t ht
  simpa only [unitMass, unitW, weight, sub_self, rpow_zero] using hx t ht

end Thermal.Stability.Rate.Leading
