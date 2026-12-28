module

public import FccOscillation
public import FccNearest

/-! P16–P21. Deduce a full chart from a construction and the averaged displacement estimate. -/

public section

open Metric

namespace Fcc

/-- Enlarging the constant leaves the construction data unchanged. -/
theorem construction_mono {α T C D : ℝ} {X : Finset Point} {u : Point → Point}
    (h : construction α T C X u) (hα : 0 ≤ α) (hle : C ≤ D) :
    construction α T D X u := by
  obtain ⟨hm, hh, hc, hf, hi, hd⟩ := h
  have he := mul_le_mul_of_nonneg_right hle hα
  refine ⟨hm, hh, hc, hf, ?_, ?_⟩
  · intro F hF hs
    obtain ⟨hi', R, b, hr, hb⟩ := hi F hF hs
    exact ⟨hi', R, b, hr, fun z hz => (hb z hz).trans he⟩
  filter_upwards [hd] with z hz
  obtain ⟨ht, R, hr, he'⟩ := hz
  exact ⟨ht, R, hr, he'.trans he⟩

/-- The sole analytic input here is an averaged estimate on every contained ball. -/
theorem chartOfSquareFit (hd : degreeClaim)
    (hbuild : ∃ L a C : ℝ, 16 < L ∧ 0 < a ∧ 0 < C ∧
      ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, separated α X →
      ∀ x ∈ X, ∀ T : ℝ, 10 ≤ T → (∀ y ∈ bad α L X, 100 * T ≤ dist y x) →
        ∃ u : Point → Point, u 0 = x ∧ construction α T C X u)
    (hfit : ∀ C : ℝ, 0 < C → ∃ D : ℝ, C ≤ D ∧ ∀ (α T : ℝ) (X : Finset Point) (u : Point → Point),
      0 < α → 10 ≤ T → construction α T C X u → squareFit T (D * α) u) :
    chartClaim := by
  obtain ⟨L, a, C, hL, ha, hC, hc⟩ := hbuild
  obtain ⟨b, hb, hh⟩ := chartOfConstruction hd
  obtain ⟨D, hD, hf⟩ := hfit C hC
  have hp := hC.trans_le hD
  let c := min a (min b (1 / (480 * D)))
  have hs : 24 * D * c < 1 / 10 := by
    have h : c ≤ 1 / (480 * D) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity : 0 < 480 * D)).mp h]
  refine ⟨L, c, 24 * D, hL, by unfold c; positivity, by positivity, hs, ?_⟩
  intro α hα hsmall X hX x hx T ht hfar
  obtain ⟨ha', hb', -⟩ := (show α < a ∧ α < b ∧ α < 1 / (480 * D) by
    simpa only [c, lt_min_iff] using hsmall)
  obtain ⟨u, hx', hu⟩ := hc α hα ha' X hX x hx T ht hfar
  have hm := hf α T X u hα ht hu
  have hcont := hu.2.2.1
  refine ⟨u, hh hα hb' ((mul_lt_mul_of_pos_left hsmall (by positivity)).trans hs)
    ht hX hx' (construction_mono hu hα.le (by linarith))
    (estimatesOfFit hα.le hp.le hm hcont) ?_⟩
  intro z hz w hw
  rw [mul_assoc 24]
  exact distortionOfFit (mul_nonneg hp.le hα.le) hm hcont z hz w hw

end Fcc
