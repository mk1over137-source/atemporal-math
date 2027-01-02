/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCommon
public import Thermal.RateSupply

@[expose] public section

/-!
# Large excess for each fixed parameter close to the transition

First make the limiting overlap coefficient large. Only then take the depth
large enough to realize this excess at the chosen parameter.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {m : ℕ} {γ a b : ℝ}

/-- A continuous positive numerator wins against either vanishing denominator. -/
private theorem near_numerator (m : ℕ) (c : ℝ) (ha : 0 < a) :
    ∀ᶠ γ : ℝ in 𝓝 (1 / 2), exp (-threshold (m + 1) γ) * c * |2 * γ - 1| <
      overlapCoeff m γ * a ^ (2 * γ - 1) := by
  have ht := threshold_continuousAt (m + 1) (γ := 1 / 2) (by norm_num)
  have hl : ContinuousAt (fun y => exp (-threshold (m + 1) y) * c * |2 * y - 1|)
      (1 / 2 : ℝ) := by fun_prop
  have hr : ContinuousAt (fun y => overlapCoeff m y * a ^ (2 * y - 1)) (1 / 2 : ℝ) := by
    unfold overlapCoeff extraCoeff branchCoeff crossFloor
    fun_prop (disch := positivity)
  apply hl.eventually_lt hr
  norm_num [overlapCoeff_pos]

private theorem near_overlap (m : ℕ) (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ γ : ℝ in 𝓝[≠] (1 / 2), exp (-threshold (m + 1) γ) * c <
      overlapCoeff m γ * overlapLimit γ a b := by
  filter_upwards [eventually_mem_nhdsWithin,
    (near_numerator m c ha).filter_mono nhdsWithin_le_nhds,
    (near_numerator m c hb).filter_mono nhdsWithin_le_nhds] with γ hne hl hr
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hne) with h | h
  · rw [overlapLimit, ite_eq_left h, ← mul_div_assoc, lt_div_iff₀ (by linarith)]
    rwa [abs_of_neg (by linarith : 2 * γ - 1 < 0), neg_sub] at hl
  rw [overlapLimit, ite_eq_right h.not_gt, ite_eq_right h.ne', ← mul_div_assoc,
    lt_div_iff₀ (by linarith)]
  rwa [abs_of_pos (by linarith : 0 < 2 * γ - 1)] at hr

/-- For every prescribed coefficient, sufficiently near temperatures admit
at least that much extra mass at all sufficiently large depths. -/
theorem near_surplus {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hm : 0 < m) (c : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝[≠] (1 / 2), γ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ᶠ x in atTop, ∃ hx : 0 ≤ x, aboveCore ν m γ (poleAt_internal hx)
        (exp (-threshold (m + 1) γ) * (c * scale γ x)) := by
  have ha := mul_pos (by norm_num : (0 : ℝ) < 8) (groupRadius_pos hm)
  have hb : (0 : ℝ) < 1 / 4 := by norm_num
  have hi : ∀ᶠ γ : ℝ in 𝓝 (1 / 2), γ ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhds one_half_pos (by norm_num)
  filter_upwards [hi.filter_mono nhdsWithin_le_nhds, near_overlap m c ha hb] with γ hγ h
  have ht := ((overlap_limit ha hb γ).2.const_mul (overlapCoeff m γ)).eventually_const_lt h
  refine ⟨hγ, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), width_small (8 * groupRadius m) hb, ht]
    with x hx hs hl
  refine ⟨hx, (aboveCore_overlap hν hm hγ.1.le hγ.2.le hx hs.le).mono ?_⟩
  rw [← mul_div_assoc] at hl
  rw [← mul_assoc]
  exact ((lt_div_iff₀ (scale_positive γ hx)).mp hl).le

end Thermal.Stability.Rate.Leading
