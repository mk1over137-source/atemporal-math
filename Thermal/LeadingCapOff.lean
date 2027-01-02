/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapWitness

@[expose] public section

/-!
# A fixed power controls an individual displaced label
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


variable {ν : Measure Circle} [ν.IsHaarMeasure] {h : ℝ}

theorem displaced (hν : ν.real univ = 2 * π) (m : ℕ) (hh : 0 < h) (hl : h < 1 / 2) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in atTop, ∀ t ≤ (5 / 4 : ℝ),
      (∫ z in Metric.ball (1 : Circle) t,
        tilted h (balancedPool m x) (-poleAt x) z ∂ν) ≤ L * exp (-h * x) := by
  have hg : h < 1 := by linarith
  obtain ⟨M, hM, hm⟩ := eventual_poles hν hh.le hg.le
  have hk := comparisonCost_pos m zero_le_one
  refine ⟨_, wrongCost_pos h hk hM.le, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (0 : ℝ)] with x hx hx' t ht
  obtain ⟨hw, hv, _, hp⟩ := hx
  have hd : 0 < width x := exp_pos _
  have ha := poleAt_internal hx'
  have hb := opposite ha
  have he : -south (width x) = poleAt x := by rw [south, neg_neg]; rfl
  have hc := pool_continuous m ha hb
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := ν)
  have hn z := (pool_pos m ha hb z).le
  have hi' := show Integrable (fun _ : Circle => (0 : ℝ)) ν from integrable_const _
  have hm' := show ∀ᵐ z ∂ν, pool m (poleAt x) (-poleAt x) z ≤
      1 * pool m (poleAt x) (-poleAt x) z + 0 from ae_of_all _ fun _ => by simp
  have h₁ : ‖pole (-south (width x)) (poleAt x)‖ ≤ 1 / 2 := by
    rw [he, pole_self, norm_zero]; norm_num
  have h₂ : ‖pole (south (width x)) (-poleAt x)‖ ≤ 1 / 2 := by
    change ‖pole (-poleAt x) (-poleAt x)‖ ≤ 1 / 2
    rw [pole_self, norm_zero]; norm_num
  have hs := restricted_comparison hν hh.le hg.le hk.le hd le_rfl hb
    (show ‖-south (width x)‖ < 1 by rwa [he]) hn hc.measurable hi (fun _ => le_rfl) hi'
    (by simp) hm' hM.le hv hp (measurableSet_ball (x := (1 : Circle)) (ε := t)) fun _ hz =>
      inside_comparison m zero_le_one hd hw ha hb h₁ h₂ ht hz
  rw [Real.zero_rpow (sub_pos.mpr hg).ne', mul_zero, add_zero, scale, ite_eq_left hl] at hs
  exact hs

end Thermal.Stability.Rate.Leading.Cap
