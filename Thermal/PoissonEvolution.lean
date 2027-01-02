/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PoissonTime
public import Thermal.DysonMeasure

@[expose] public section

/-!
# The positive-time evolution of the actual circular measure
-/

open MeasureTheory Set Filter Topology Real

noncomputable section

namespace Thermal.Poisson

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

private theorem project_cont (z : ℝ × (Fin n → Circle)) (i : Fin n) :
    ContinuousAt (fun r : ℝ × (Fin n → Circle) => (r.1, r.2 i)) z :=
  (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).continuousAt

variable (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
  (hp : ∀ r, 0 < r → ∀ x, 0 < p n t r x)
include ht hp

private theorem tilt_cont (γ : ℝ) {z : ℝ × (Fin n → Circle)} (hz : 0 < z.1) :
    ContinuousAt (fun r : ℝ × (Fin n → Circle) => tilt γ (V t) (p n t) r.1 r.2) z := by
  unfold tilt
  apply ContinuousAt.rexp
  refine tendsto_finsetSum _ fun i _ => ?_
  have hV := (V_cont ht (z := (z.1, z.2 i)) hz).comp
    (f := fun r : ℝ × (Fin n → Circle) => (r.1, r.2 i)) (project_cont z i)
  have hP := (p_cont ht n (z := (z.1, z.2 i)) hz).comp
    (f := fun r : ℝ × (Fin n → Circle) => (r.1, r.2 i)) (project_cont z i)
  exact ((continuousAt_const (y := 2 * γ)).mul hV).add
    ((continuousAt_const (y := 1 - γ)).mul (hP.log (hp _ hz _).ne'))

private theorem score_cont (γ : ℝ) {z : ℝ × (Fin n → Circle)} (hz : 0 < z.1) :
    ContinuousAt (fun r : ℝ × (Fin n → Circle) =>
      score γ (V' t) (p n t) (p' n t) r.1 r.2) z := by
  simp_rw [score, p'_eq, V'_eq]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hd (m : ℕ) := (field_cont ht m (z := (z.1, z.2 i)) hz).comp
    (f := fun r : ℝ × (Fin n → Circle) => (r.1, r.2 i)) (project_cont z i)
  have hP := (p_cont ht n (z := (z.1, z.2 i)) hz).comp
    (f := fun r : ℝ × (Fin n → Circle) => (r.1, r.2 i)) (project_cont z i)
  exact ((continuousAt_const (y := 2 * γ)).mul (hd 1).neg).add
    ((continuousAt_const (y := 1 - γ)).mul
      ((((continuousAt_const (y := 2 / (n : ℝ))).mul (hd 2)).neg).div hP (hp _ hz _).ne'))

theorem tilt_continuous (γ : ℝ) (hs : 0 < s) :
    Continuous (tilt (n := n) γ (V t) (p n t) s) :=
  continuous_iff_continuousAt.mpr fun x =>
    (tilt_cont ht hp γ (z := (s, x)) hs).comp (continuousAt_const.prodMk continuousAt_id)

theorem regular (μ : Measure (Fin n → Circle)) [IsProbabilityMeasure μ] (γ : ℝ) (hs : 0 < s) :
    TiltRegular μ γ (V t) (V' t) (p n t) (p' n t) s := by
  let D := fun z : ℝ × (Fin n → Circle) => tilt γ (V t) (p n t) z.1 z.2 *
    score γ (V' t) (p n t) (p' n t) z.1 z.2
  have hc (z) (hz : 0 < z.1) : ContinuousAt D z :=
    (tilt_cont ht hp γ hz).mul (score_cont ht hp γ hz)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hi := (tilt_continuous ht hp γ hs).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _)
    apply ne_of_gt
    unfold partition tilt
    rw [integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hi,
      Function.support_eq_univ (fun _ => (exp_pos _).ne')]
    simp
  · filter_upwards [Ioi_mem_nhds hs] with u hu
    exact (tilt_continuous ht hp γ hu).aestronglyMeasurable
  · exact (show Continuous (fun x => D (s, x)) from continuous_iff_continuousAt.mpr fun x =>
      (hc (s, x) hs).comp (continuousAt_const.prodMk continuousAt_id)).aestronglyMeasurable
  · let U := Icc (s / 2) (s + 1)
    have hU (u) (hu : u ∈ U) := (half_pos hs).trans_le hu.1
    have hc' : ContinuousOn D (U ×ˢ univ) :=
      fun z hz => (hc z (hU _ hz.1)).continuousWithinAt
    obtain ⟨b, hb⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc'
    exact ⟨U, fun _ => b, Icc_mem_nhds (half_lt_self hs) (by linarith), integrable_const _,
      ae_of_all _ fun x u hu => hb (u, x) ⟨hu, mem_univ _⟩, fun u hu => hp u (hU u hu),
      fun u hu => V_deriv ht (hU u hu), fun u hu => p_deriv ht n (hU u hu)⟩

omit hp in
theorem tilt_limit (γ : ℝ) (x : Fin n → Circle) :
    Tendsto (fun s => tilt γ (V t) (p n t) s x) atTop (𝓝 1) := by
  have hV (i) : Tendsto (fun s => V t s (x i)) atTop (𝓝 0) := by
    refine (field_limit ht 0 (x i)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs using (V_eq t hs _).symm
  have hP (i) : Tendsto (fun s => p n t s (x i)) atTop (𝓝 1) := by
    have h := ((field_limit ht 1 (x i)).const_mul (2 / (n : ℝ))).const_add 1
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs using (p_eq n t hs _).symm
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    ((hV i).const_mul (2 * γ)).add (((hP i).log one_ne_zero).const_mul (1 - γ))
  simpa [tilt] using h.rexp

private theorem tilt_bound (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    ∃ B : ℝ, ∀ s, 1 ≤ s → ∀ x : Fin n → Circle, ‖tilt γ (V t) (p n t) s x‖ ≤ B := by
  let M (m : ℕ) := ∑' k : ℕ, ((k : ℝ) + 1) ^ m * ‖abelMode t 1 k‖
  let c := 2 * γ * M 0 + (1 - γ) * (2 / (n : ℝ) * M 1)
  refine ⟨exp (∑ _i : Fin n, c), fun s hs x => ?_⟩
  have hs' : 0 < s := zero_lt_one.trans_le hs
  rw [tilt, Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
  refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
  · rw [V_eq t hs']
    exact mul_le_mul_of_nonneg_left (field_bound ht 0 hs _) (by positivity)
  · refine mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (hp _ hs' _)).trans ?_)
      (sub_nonneg.mpr hγ')
    rw [p_eq n t hs', add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (field_bound ht 1 hs _) (by positivity)

theorem equilibrium (μ : Measure (Fin n → Circle)) [IsProbabilityMeasure μ]
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    Tendsto (partition μ γ (V t) (p n t)) atTop (𝓝 1) := by
  obtain ⟨B, hB⟩ := tilt_bound ht hp hγ hγ'
  have he : (∫ _x : Fin n → Circle, (1 : ℝ) ∂μ) = 1 := by simp
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (F := tilt γ (V t) (p n t))
    (fun _ => B) ?_ ?_ (integrable_const _)
    (ae_of_all _ fun x => tilt_limit ht γ x)
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact (tilt_continuous ht hp γ hs).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with s hs using ae_of_all _ (hB s hs)

omit ht hp in
/-- Evolution built directly from the circular ensemble with the exact Dyson constant. -/
def evolution (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    {t : ℕ → ℂ} (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hp : ∀ s, 0 < s → ∀ x, 0 < p n t s x) : Evolution n γ Circle t where
  ref := ensemble ν (chordProduct (n := n)) γ (angleCost n γ)
  V := V t
  V' := V' t
  p := p n t
  p' := p' n t
  finite := ht
  regular _ hs := by
    let _ := Dyson.ensemble_probability ν hν n hγ
    exact regular ht hp _ γ hs
  equilibrium := by
    let _ := Dyson.ensemble_probability ν hν n hγ
    exact equilibrium ht hp _ hγ hγ'

end Thermal.Poisson
