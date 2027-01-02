/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCommon

@[expose] public section

/-!
# Changing the temperature before the first cut
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {n : ℕ} {ν : Measure Circle}
    {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ} {u v g : ℝ}

/-- The excess at an interior reference temperature can be bounded without
estimating the derivative of the interaction. Use nonnegativity at v, on
the opposite side of u from the target g. -/
private theorem excess_interpolate {w : ℝ}
    (h : deficit ν u P ρ ≤ threshold n u) (hv : 0 ≤ deficit ν v P ρ)
    (hw : 0 ≤ w) (he : g - u = w * (u - v)) :
    deficit ν g P ρ - threshold n g ≤
      dysonCost n g - threshold n g - (dysonCost n u - threshold n u) +
        w * (dysonCost n v - (dysonCost n u - threshold n u)) := by
  let F (r : ℝ) := deficit ν r P ρ - dysonCost n r
  have hlin : F g - F u = w * (F u - F v) := by
    rw [sub_eq_iff_eq_add.mp he]
    unfold F deficit
    ring
  unfold F at hlin
  linarith only [hlin, h, mul_le_mul_of_nonneg_left h hw, mul_nonneg hw hv]

private theorem excess_eventually (n : ℕ) (hg : 0 < g) (hv : v ≠ g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 g,
      dysonCost n g - threshold n g - (dysonCost n u - threshold n u) +
        (g - u) / (u - v) * (dysonCost n v - (dysonCost n u - threshold n u)) < ε := by
  let C (u : ℝ) := dysonCost n u - threshold n u
  have hc : ContinuousAt C g :=
    (dysonCost_continuousAt n hg.le).sub (threshold_continuousAt n hg.le)
  have ht : Tendsto (fun u : ℝ => C g - C u + (g - u) / (u - v) * (dysonCost n v - C u))
      (𝓝 g) (𝓝 0) := by
    have hid : Tendsto (fun z : ℝ => z) (𝓝 g) (𝓝 g) := tendsto_id
    have hw := (hid.const_sub g).div
      (tendsto_id.sub_const v) (sub_ne_zero.mpr hv.symm)
    simpa only [sub_self, zero_div, zero_mul, add_zero, Pi.div_apply, id_eq] using
      (hc.tendsto.const_sub (C g)).add (hw.mul (hc.tendsto.const_sub (dysonCost n v)))
  exact ht.eventually (gt_mem_nhds hε)

variable [ν.IsHaarMeasure]

/-- Uniform transfer of the qualitative deficit test to the limiting temperature. -/
theorem deficit_at_limit (hν : ν.real univ = 2 * π) (hn : 0 < n)
    (hg : 0 < g) (hg' : g < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 g, ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ), CircleData ν P ρ →
      deficit ν u P ρ ≤ threshold n u → deficit ν g P ρ < threshold n g + ε := by
  obtain ⟨a, ha, hag⟩ := exists_between hg
  obtain ⟨b, hgb, hb⟩ := exists_between hg'
  filter_upwards [excess_eventually n hg hag.ne hε, excess_eventually n hg hgb.ne' hε,
    Ioo_mem_nhds hag hgb] with u h₁ h₂ hu P ρ d h
  rw [add_comm, ← sub_lt_iff_lt_add]
  rcases le_total u g with hgu | hgu
  · have hp := sub_pos.mpr hu.1
    exact (excess_interpolate h (d.nonneg hν ha (hag.trans hg') hn)
      (div_nonneg (sub_nonneg.mpr hgu) hp.le) (div_mul_cancel₀ (g - u) hp.ne').symm).trans_lt h₁
  have hp := sub_neg.mpr hu.2
  exact (excess_interpolate h (d.nonneg hν (hg.trans hgb) hb hn)
    (div_nonneg_of_nonpos (sub_nonpos.mpr hgu) hp.le)
    (div_mul_cancel₀ (g - u) hp.ne).symm).trans_lt h₂

end Thermal.Stability.Rate.Leading
