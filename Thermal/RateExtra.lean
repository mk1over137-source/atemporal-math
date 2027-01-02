/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGain
public import Thermal.RateOverlap

@[expose] public section

/-!
# Extra mass off the disjoint caps

It suffices to minorize the reference on a region where every kept
branch vanishes, and to bound that minorant from below in integral.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {γ x u v : ℝ} {a : ℂ} {ν : Measure Circle}

/-- A real choice of the interior parameter on the tail. -/
def poleAt (x : ℝ) : ℂ := ((1 - width x : ℝ) : ℂ)

theorem poleAt_re (x : ℝ) : 1 - (poleAt x).re = width x := by
  simp [poleAt]

theorem poleAt_norm (hx : 0 ≤ x) : ‖poleAt x‖ = 1 - width x := by
  have h : width x ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [poleAt, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h)]

theorem poleAt_internal (hx : 0 ≤ x) : ‖poleAt x‖ < 1 := by
  rw [poleAt_norm hx]
  exact sub_lt_self _ (exp_pos _)

theorem aboveCore.mono {ha : ‖a‖ < 1} (h : aboveCore ν m γ ha u) (hv : v ≤ u) :
    aboveCore ν m γ ha v :=
  (add_le_add_right hv _).trans h

/-- Pay for a fixed positive multiple of a single overlap integral.
No upper bound on the available excess is assumed. -/
theorem surplus_of_overlap {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : ∀ᶠ x in atTop, ∃ hx : 0 ≤ x, aboveCore ν m γ (poleAt_internal hx)
      (r * overlap γ p q x)) : surplus ν m γ := by
  obtain ⟨c, _, T, hc, _, hT⟩ := overlap_bounds hp hq γ
  let A := exp (-threshold (m + 1) γ)
  have ha : 0 < A := exp_pos _
  refine ⟨r * c / A, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop T] with x hs ht
  obtain ⟨hx, h'⟩ := hs
  refine ⟨_, poleAt_internal hx, (poleAt_re x).le, h'.mono ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hT x ht).1 hr.le)
  change A * _ ≤ _
  rw [← mul_assoc, mul_div_cancel₀ _ ha.ne', mul_assoc]

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

include hν

theorem aboveCore_of_extra (ha : ‖a‖ < 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    {E : (Fin (m + 1) → Circle) → ℝ} (hi : Integrable E (Measure.pi fun _ => ν))
    (h : ∀ y, Function.Injective y → 0 < E y →
      (∀ i, y ∉ capEvent i) ∧ E y ≤ weight ν γ (pool m a (-a)) (pool m a (-a)) y)
    (hl : u ≤ ∫ y, E y ∂Measure.pi (fun _ => ν)) : aboveCore ν m γ ha u := by
  let _ := Weighted.haar_nullSingleton ν
  have hb := coreSum_integrable (ν := ν) m ha hγ
  unfold aboveCore supply
  refine (add_le_add_right hl _).trans ?_
  rw [← integral_add hb hi]
  refine integral_mono_ae (hb.add hi) (weight_pool_integrable m ha hγ hg) ?_
  filter_upwards [distinct_ae ν] with y hy
  change coreSum m ha γ y + E y ≤ _
  by_cases hp : 0 < E y
  · obtain ⟨h0, he⟩ := h y hy hp
    rw [coreSum_zero ha γ h0, zero_add]
    exact he
  exact (add_le_of_nonpos_right (le_of_not_gt hp)).trans (coreSum_point hν ha hγ hg hy)

end Thermal.Stability.Rate
