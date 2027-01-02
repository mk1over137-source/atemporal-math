/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionPairPoint

@[expose] public section

/-!
# The averaged regular block is a test for the singular limit
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

open Morris

variable {ν : Measure Circle} [ν.IsHaarMeasure] {l : ℕ}
    {x γ : ℕ → ℝ} {a : ℕ → ℂ} {I : ℕ → Set Circle}

/-- Integrate the regular block first, leaving the pair as parameters. -/
def regularMean (ν : Measure Circle) (l : ℕ) (a : ℂ) (I : Set Circle) (g : ℝ)
    (y : Fin 2 → Circle) := ∫ w, regular l a I g (y, w) ∂configBase ν l

theorem regular_test (ν : Measure Circle) [ν.IsHaarMeasure] (l : ℕ)
    (hf : Frame x (fun k => -a k) I (-1)) (hr : Frame x a (fun k => (I k)ᶜ) 1)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) :
    Test (fun k => -a k) (-1) (fun k => regularMean ν l (a k) (I k) (γ k))
      (moment ν l (1 / 2) (1 / 2) 1) := by
  obtain ⟨B,_,hb⟩ := regular_uniform l hf hr hγ
  constructor
  · filter_upwards [hr.inside, interior hγ] with k ha hg
    exact ((regular_measurable l ha (hf.measurable k) hg.1).stronglyMeasurable
      |>.integral_prod_right' (ν := configBase ν l)).measurable
  · refine ⟨B * (configBase ν l).real univ, ?_⟩
    filter_upwards [hb] with k hk y
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun w => hk (y, w))
  intro y hy
  unfold regularMean moment
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [hr.inside, interior hγ] with k ha hg
    exact ((regular_measurable l ha (hf.measurable k) hg.1).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [hb] with k hk
    exact ae_of_all _ fun w => hk (y k, w)
  exact (avoid_pole ν l 1).mono fun _ hw => regular_limit hf hr hγ hy hw

private theorem singular_int (ν : Measure Circle) [ν.IsHaarMeasure] (n : ℕ)
    {a : ℂ} {I : Set Circle} {c g : ℝ} (ha : ‖a‖ < 1) (hI : MeasurableSet I)
    (hc : 0 ≤ c) (hg : 0 < g) :
    Integrable (singular n a I c g) (configBase ν n) := by
  have h : Continuous (fun z : Fin n → Circle => Sharp.P n g z * ∏ i, factor a c g (z i)) :=
    (Sharp.P_continuous _ hg.le).mul (continuous_finsetProd _ fun i _ =>
      (factor_continuous ha hc g).comp (continuous_apply i))
  exact (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    (allowed_measurable _ _ hI)

private theorem paired_eq (ν : Measure Circle) [ν.IsHaarMeasure] {a : ℂ} {I : Set Circle}
    {B g : ℝ} (ha : ‖a‖ < 1) (hI : MeasurableSet I) (hg : 0 < g)
    (hb : ∀ z, ‖regular l a I g z‖ ≤ B) :
    (∫ z, paired l a I g z ∂blocksBase ν 2 l) =
      ∫ y, singular 2 (-a) I (l + 1 : ℕ) g y * regularMean ν l a I g y ∂configBase ν 2 := by
  have hs := singular_int ν 2 (opposite ha) hI
    (show 0 ≤ ((l + 1 : ℕ) : ℝ) by positivity) hg
  have hi : Integrable (paired l a I g) (blocksBase ν 2 l) :=
    (hs.comp_fst _).mul_bdd (regular_measurable _ ha hI hg).aestronglyMeasurable (ae_of_all _ hb)
  rw [integral_prod _ hi]
  simp_rw [paired, integral_const_mul, regularMean]

theorem pair_integral_limit (hν : ν.real univ = 2 * π) (l : ℕ)
    (hf : Frame x (fun k => -a k) I (-1)) (hr : Frame x a (fun k => (I k)ᶜ) 1)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => (∫ z, paired l (a k) (I k) (γ k) z ∂blocksBase ν 2 l) /
      area (γ k) (width (x k)) π)
      atTop (𝓝 (2 * (2 * (insertion 1 (1 / 2) * moment ν l (1 / 2) (1 / 2) 1)))) := by
  have ht := regular_test ν l hf hr hγ
  have hs := singular_limit (m := 1) hν hf hγ hx
    (show 0 ≤ ((l + 1 : ℕ) : ℝ) by positivity) ht
  rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num] at hs
  obtain ⟨_,_,hb⟩ := regular_uniform l hf hr hγ
  refine hs.congr' ?_
  filter_upwards [hr.inside, interior hγ, hb] with k ha hg hh
  rw [paired_eq ν ha (hf.measurable k) hg.1 hh]

end Thermal.Stability.Rate.Leading.Transition
