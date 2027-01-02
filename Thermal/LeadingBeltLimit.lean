/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltProfiles
public import Thermal.LeadingPositive

@[expose] public section

/-!
# The optimized belt integral above the transition

Keep the aperture fixed for the limit of the normalized profiles. Only
the limiting angular surplus is integrated up to the poles.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {m : ℕ} {g δ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]
  {γ x : ℕ → ℝ}

/-- On a fixed belt compactness gives a common bound for the normalized
integrand, including at width zero. -/
private theorem model_bound (m : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ q ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2) ×ˢ beltG δ,
      ‖model m q‖ ≤ B := by
  apply (isCompact_Icc.prod (isCompact_Icc.prod (closed_belt δ).isCompact)).exists_bound_of_continuousOn
  intro q hq
  exact (model_continuous m (one_half_pos.trans_le hq.1.1)
    (hq.2.1.2.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)) hδ hq.2.2).continuousWithinAt

private theorem model_limit (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ)
    (hl : 1 / 2 < g) (hu : g < 1) (hδ : 0 < δ)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => ∫ z in beltG δ, model m (γ k, width (x k), z) ∂ν)
      atTop (𝓝 (∫ z in beltG δ, angular m g z ∂ν)) := by
  have hs := (closed_belt δ).measurableSet
  have hd : Tendsto (fun k => width (x k)) atTop (𝓝 0) := width_zero.comp hx
  have hm (k : ℕ) : Measurable (fun z => model m (γ k, width (x k), z)) := by
    unfold model surplusAt radial
    fun_prop
  obtain ⟨B,hB⟩ := model_bound m hδ
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (.of_forall fun k => (hm k).aestronglyMeasurable) ?_ (integrable_const _)
    (ae_restrict_of_forall_mem hs fun z hz => ?_)
  · filter_upwards [hγ.eventually (Icc_mem_nhds hl hu), hd.eventually_lt_const one_half_pos]
      with k hk hk'
    exact ae_restrict_of_forall_mem hs fun z hz =>
      hB _ ⟨hk, ⟨(exp_pos _).le, hk'.le⟩, hz⟩
  rw [← model_zero]
  have hc := model_continuous m (q := (g, 0, z)) (one_half_pos.trans hl) zero_lt_one hδ hz
  exact hc.tendsto.comp (hγ.prodMk_nhds (hd.prodMk_nhds tendsto_const_nhds))

private theorem fixed_belt (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ)
    (hl : 1 / 2 < g) (hu : g < 1) (hδ : 0 < δ)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => γ k * (∫ z in beltG δ, beltS m (γ k) (x k) z -
      balancedPool m (x k) z ∂ν) / width (x k))
      atTop (𝓝 (g * ∫ z in beltG δ, angular m g z ∂ν)) := by
  apply (hγ.mul (model_limit ν m hl hu hδ hγ hx)).congr'
  filter_upwards [hx.eventually_ge_atTop 0, hγ.eventually_const_lt (one_half_pos.trans hl)]
    with k hk hk'
  rw [mul_div_assoc, ← integral_div]
  exact congrArg (γ k * ·) (integral_congr_ae
    (ae_of_all _ fun z => (beltS_scaled m hk' hk z).symm))

private theorem shrink_caps (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hl : 1 / 2 < g) (hu : g < 1) :
    Tendsto (fun δ => g * ∫ z in beltG δ, angular m g z ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (belt (m + 1) g)) := by
  have h := angular_mass hν hm hl hu
  have hi : Integrable (angular m g) ν := by
    apply Integrable.of_integral_ne_zero
    exact right_ne_zero_of_mul ((h.trans_ne (belt_pos (by omega) hl hu).ne'))
  rw [← h]
  apply Tendsto.const_mul
  have hs (δ) := (closed_belt δ).measurableSet
  simp_rw [← integral_indicator (hs _)]
  let _ := Weighted.haar_nullSingleton ν
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖angular m g z‖)
    (.of_forall fun δ => hi.aestronglyMeasurable.indicator (hs δ))
    (.of_forall fun δ => ae_of_all _ fun z => ?_) hi.norm ?_
  · by_cases hz : z ∈ beltG δ
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz, norm_zero]
    exact norm_nonneg _
  filter_upwards [ν.ae_ne 1, ν.ae_ne (-1)] with z h₁ h₂
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_lt_nhds (lt_min (dist_pos.mpr h₁) (dist_pos.mpr h₂))).filter_mono
    nhdsWithin_le_nhds] with δ hδ
  have hz : z ∈ beltG δ := by
    simp only [beltG, mem_compl_iff, mem_union, Metric.mem_ball, not_or, not_lt]
    exact le_min_iff.mp hδ.le
  exact (indicator_of_mem hz _).symm

/-- The optimal one-point surplus yields the beta coefficient in the
iterated aperture and width limits. -/
theorem belt_limit (hν : ν.real univ = 2 * π) (hm : 0 < m) : beltLimit ν m := by
  intro γ x g hl hu hγ hx ε hε
  have ha := shrink_caps hν hm hl hu
  filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp ha _ (half_pos hε))] with δ hδ he
  have ht := fixed_belt ν m hl hu hδ hγ hx
  filter_upwards [(Metric.tendsto_nhds.mp ht _ (half_pos hε))] with k hk
  rw [← Real.dist_eq]
  exact (dist_triangle _ _ _).trans ((add_le_add hk.le he.le).trans_eq (add_halves ε))

end Thermal.Stability.Rate.Leading.Belt
