/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltCompare

@[expose] public section

/-!
# The marked integral with an error small compared with the width
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {δ g K D η : ℝ}
  {x γ : ℕ → ℝ} {s : ℕ → Circle → ℝ}

private theorem small_factor (hν : ν.real univ = 2 * π) (hx : Tendsto x atTop atTop)
    (hi : ∀ᶠ k in atTop, Integrable (s k) ν)
    (hs : Tendsto (fun k => ∫ z, |s k z - balancedPool m (x k) z| ∂ν) atTop (𝓝 0))
    (hK : 0 < K) (hD : 0 < D) (hη : 0 < η) (L : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, ∀ᶠ k in atTop,
      K * (ε + L * ((1 + ∫ z, error m (x k) r (s k) z ∂ν) ^ m - 1)) ∈ Ioo 0 (η / D) := by
  let ε := η / (2 * K * D)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, fun r => ?_⟩
  have he := error_zero m hx hi hν hs r
  have ht := (((((he.const_add 1).pow m).sub_const 1).const_mul L).const_add ε).const_mul K
  rw [add_zero, one_pow, sub_self, mul_zero, add_zero] at ht
  have hh : K * ε < η / D := by
    unfold ε
    field_simp
    linarith
  exact ht.eventually (Ioo_mem_nhds (mul_pos hK hε) hh)

private theorem normalize_error {w a b u : ℝ}
    (hD : 0 < D) (hw : 0 < w) (ha : |a - b| ≤ u * b)
    (hb : b ≤ D * w) (hu : u ∈ Ioo 0 (η / D)) :
    dist ((a - b) / w) 0 < η := by
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  refine ha.trans_lt ((mul_le_mul_of_nonneg_left hb hu.1.le).trans_lt ?_)
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hD).mp hu.2) hw

/-- The exceptional coordinate can be either the singleton or any grouped
coordinate. The onset can depend on the fixed aperture. -/
theorem marked_limit (hν : ν.real univ = 2 * π) (i l : Fin (m + 1)) (hm : 0 < m)
    (hl : 1 / 2 < g) (hu : g < 1) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (hs : ∀ᶠ k in atTop, Measurable (s k) ∧ (∀ z, 0 ≤ s k z) ∧ Integrable (s k) ν)
    (ht : Tendsto (fun k => ∫ z, |s k z - balancedPool m (x k) z| ∂ν) atTop (𝓝 0))
    {C : ℝ} (hc : ∀ᶠ k in atTop, (∫ z in beltG δ, s k z ∂ν) ≤ C * width (x k)) :
    Tendsto (fun k => (((m + 1 : ℕ) : ℝ) *
      (∫ y in marked i l δ, balancedW ν m (γ k) (x k) (s k) y ∂configBase ν (m + 1)) -
      oneMass ν i l (γ k) (x k) δ (s k)) / width (x k)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hcap⟩ := branch_uniform m
  obtain ⟨B,hB,hcross⟩ := cross_control i l hδ hd
  let D := (δ ^ 2)⁻¹ * (2 * (m + 1 : ℝ)) + |C|
  have hD : 0 < D := by unfold D; positivity
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨ε,hε,he⟩ := small_factor hν hx (hs.mono fun _ hk => hk.2.2) ht hK hD hη (2 * B + 1)
  obtain ⟨r,hr,hr',hf⟩ := hcross ε hε
  filter_upwards [hs, hc, hγ.eventually (Ioo_mem_nhds hl hu), hx.eventually_ge_atTop 0,
    (width_zero.comp hx).eventually_lt_const hr, he r] with k hk hc' hγ' hx' hw he'
  obtain ⟨hM,hp,hi⟩ := hk
  have hg : 0 ≤ γ k := (one_half_pos.trans hγ'.1).le
  have hd' : 0 < width (x k) := exp_pos _
  have hb := oneMass_bound hν i l hm hx' hδ hg hγ'.2.le hM hp hi
    (hc'.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hd'.le))
  have hgg := Ioo_subset_Icc_self hγ'
  exact normalize_error hD hd'
    (marked_bound hν hm hx' hg hγ'.2 hM hp hi (hcap _ hgg _ hx' i) (error_int m hx' hi r)
      (fun _ hy => bulk_bound hm hx' hg hγ'.2.le hp hd hB hε hr hr' (hf _ hgg _ hw) hy)) hb he'

end Thermal.Stability.Rate.Leading.Belt
