/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.Packet
import LogGas.SharpLine

/-!
# Compactly supported one-particle competitors
-/

open MeasureTheory Real Filter Set
open scoped ENNReal Topology

noncomputable section

namespace Thermal.Packet

open LogGas
private theorem base :
    Integrable (cross (cauchyDensity 1) (cauchyDensity 1)) ∧
    energy (cauchyDensity 1) (cauchyDensity 1) - entropy (cauchyDensity 1) = log (2 * π) := by
  obtain ⟨⟨⟨hm, h0, h1⟩, hmom, hent⟩, ⟨hmarg, hd, hi⟩, he⟩ := theoremL_line_sharp (N := 1) one_pos
  have hh := (theoremL_line one_pos hm h0 h1 hmom hent (cauchyLaw 1) hmarg hd hi).2.1
  have h : Integrable (cross (cauchyDensity 1) (cauchyDensity 1)) := by
    exact hh.neg.congr (ae_of_all _ fun z => by simp [cross])
  refine ⟨h, ?_⟩
  rw [Measure.volume_eq_prod] at h
  have hz (i : Fin 1) : Finset.univ.erase i = ∅ := by fin_cases i; decide
  simp only [hz, Finset.sum_empty, Finset.sum_const_zero, integral_zero, Nat.cast_one, one_mul] at he
  rw [energy, Measure.volume_eq_prod, integral_prod _ h]
  unfold entropy cross
  linarith only [he]

private def cut (f : ℝ → ℝ) (r : ℝ) := (Metric.closedBall (0 : ℝ) r).indicator f

private theorem cut_ent (f : ℝ → ℝ) (r : ℝ) :
    (fun x => cut f r x * log (cut f r x)) =
    (Metric.closedBall (0 : ℝ) r).indicator (fun x => f x * log (f x)) := by
  ext x
  by_cases hx : x ∈ Metric.closedBall (0 : ℝ) r <;> simp [cut, hx]

private theorem cut_cross (f : ℝ → ℝ) (r : ℝ) :
    cross (cut f r) (cut f r) = (Metric.closedBall (0 : ℝ × ℝ) r).indicator (cross f f) := by
  ext ⟨x,y⟩
  by_cases hx : |x| ≤ r <;> by_cases hy : |y| ≤ r <;>
    simp [cross, cut, Set.indicator, Metric.mem_closedBall, max_le_iff, hx, hy]

private theorem cut_lim {X : Type*} [MetricSpace X] [Zero X] [MeasureSpace X]
    [BorelSpace X]
    {g : X → ℝ} (hg : Integrable g) :
    Tendsto (fun r => ∫ x, (Metric.closedBall (0 : X) r).indicator g x)
      atTop (𝓝 (∫ x, g x)) := by
  simp_rw [integral_indicator measurableSet_closedBall]
  have he : (⋃ r : ℝ, Metric.closedBall (0 : X) r) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨dist x 0, Metric.mem_closedBall.mpr le_rfl⟩
  simpa only [he, setIntegral_univ] using tendsto_setIntegral_of_monotone
    (s := fun r : ℝ => Metric.closedBall (0 : X) r) (fun _ => measurableSet_closedBall)
    (fun _ _ h => Metric.closedBall_subset_closedBall h) hg.integrableOn

private theorem rescale {f : ℝ → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hE : Integrable (fun x => f x * log (f x))) (hD : Integrable (cross f f))
    (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) (h1 : a * (∫ x, f x) = 1) :
    let g := fun x => a * f x
    UnitLaw g ∧ energy g g - entropy g = a ^ 2 * energy f f - (a * entropy f + log a) := by
  have hi : Integrable f := Integrable.of_integral_ne_zero fun hz => by
    rw [hz, mul_zero] at h1
    exact zero_ne_one h1
  have h₁ : cross (fun x => a * f x) (fun x => a * f x) = fun z => a ^ 2 * cross f f z := by
    ext z
    unfold cross
    ring
  have h₂ : (fun x => a * f x * log (a * f x)) =
      fun x => a * (f x * log (f x)) + a * f x * log a := by
    ext x
    by_cases hz : f x = 0
    · simp [hz]
    rw [Real.log_mul ha.ne' hz]
    ring
  refine ⟨⟨measurable_const.mul hm, fun x => mul_nonneg ha.le (hp x), ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [integral_const_mul, h1]
  · rw [h₂]
    exact (hE.const_mul _).add ((hi.const_mul _).mul_const _)
  · rw [h₁]
    exact hD.const_mul _
  · exact HasCompactSupport.mul_left (f := fun _ => a) hc
  · dsimp only [energy, entropy]
    rw [h₁, integral_const_mul, h₂, integral_add (hE.const_mul a) ((hi.const_mul a).mul_const _),
      integral_const_mul, integral_mul_const, integral_const_mul, h1, one_mul]

/-- A unit mass with bounded support whose excess approaches the sharp constant. -/
theorem approx {b : ℝ} (hb : b < log (2 * π)) :
    ∃ f, UnitLaw f ∧ b < energy f f - entropy f := by
  let f := cauchyDensity 1
  have hi : Integrable f := integrable_cauchyDensity
  have he : Integrable (fun x => f x * log (f x)) := integrable_cauchy_log one_pos
  have hd : Integrable (cross f f) := base.1
  have ht : Tendsto (fun r => ∫ x, cut f r x) atTop (𝓝 1) := by
    simpa only [cut, f, integral_cauchyDensity, Nat.cast_one] using cut_lim hi
  have ht' := ht.inv₀ one_ne_zero
  have hs : Tendsto (fun r => entropy (cut f r)) atTop (𝓝 (entropy f)) := by
    unfold entropy
    simp_rw [cut_ent]
    exact cut_lim he
  have hk : Tendsto (fun r => energy (cut f r) (cut f r)) atTop (𝓝 (energy f f)) := by
    unfold energy
    simp_rw [cut_cross]
    exact cut_lim hd
  have hlim := ((ht'.pow 2).mul hk).sub ((ht'.mul hs).add (ht'.log (by simp)))
  have hlt : b < (1 : ℝ)⁻¹ ^ 2 * energy f f - (1⁻¹ * entropy f + log 1⁻¹) := by
    simpa [f, base.2] using hb
  obtain ⟨r, hr, hy⟩ := ((ht.eventually (lt_mem_nhds one_pos)).and
    (hlim.eventually (lt_mem_nhds hlt))).exists
  have hc : HasCompactSupport (cut f r) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ r) Set.support_indicator_subset
  have h0 : ∀ x, 0 ≤ cut f r x := fun x =>
    indicator_nonneg (fun _ _ => cauchyDensity_nonneg _) _
  have hv := rescale (f := cut f r) (measurable_cauchyDensity.indicator measurableSet_closedBall) h0
    (by rw [cut_ent]; exact he.indicator measurableSet_closedBall)
    (by rw [cut_cross]; exact hd.indicator measurableSet_closedBall) hc
    (inv_pos.mpr hr) (inv_mul_cancel₀ (ne_of_gt hr))
  refine ⟨_, hv.1, ?_⟩
  rw [hv.2]
  exact hy

end Thermal.Packet
