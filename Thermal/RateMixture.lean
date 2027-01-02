/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMixtureEntropy

@[expose] public section

/-!
# Uniformly mixing the singleton locations

Every branch and the average are continuous, including configurations
with coincident coordinates. The small error holds for fixed count.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n m : ℕ} {X : Type*} {ν : Measure Circle} {γ ε : ℝ} {a b : ℂ}

theorem mixture_continuous [TopologicalSpace X] {Q : Fin n → X → ℝ}
    (h : ∀ i, Continuous (Q i)) : Continuous (mixture Q) :=
  (continuous_finsetSum _ (fun i _ => h i)).div_const _

theorem ent_integrable [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (h : Continuous f) :
    Integrable (fun x => f x * log (f x)) μ :=
  (continuous_mul_log.comp h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

include hν

theorem joint_ent_bound (m : ℕ) (hγ : 0 ≤ γ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {δ : ℝ}
    (hs : ∀ i k : Fin (m + 1), i ≠ k →
      (∫ y, √(joint i a hb γ y * joint k a hb γ y) ∂Measure.pi (fun _ => ν)) ≤ δ) :
    let μ := Measure.pi (fun _ : Fin (m + 1) => ν)
    let Q := fun i : Fin (m + 1) => joint i a hb γ
    ent μ (mixture Q) ≤ (∑ i, ent μ (Q i)) / ((m + 1 : ℕ) : ℝ) -
      log (m + 1 : ℕ) + 2 * m * δ := by
  have hc (i : Fin (m + 1)) := joint_continuous i ha hb hγ
  apply mixture_ent_bound (Nat.succ_pos m) (fun i => joint_nonneg i ha hb γ)
    (fun i => joint_mass ν hν i ha hb hγ) (fun i => ent_integrable (hc i))
    (ent_integrable (mixture_continuous hc)) _ hs
  exact fun i k _ => ((hc i).mul (hc k)).sqrt.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The logarithmic gain from the number of labels has a negligible loss. -/
theorem joint_ent_small (m : ℕ) (hγ : 0 ≤ γ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ hb : ‖-poleAt x‖ < 1,
      let μ := Measure.pi (fun _ : Fin (m + 1) => ν)
      let Q := fun i : Fin (m + 1) => joint i (poleAt x) hb γ
      ent μ (mixture Q) ≤ (∑ i, ent μ (Q i)) / ((m + 1 : ℕ) : ℝ) -
        log (m + 1 : ℕ) + ε * width x := by
  let δ := ε / (2 * ((m : ℝ) + 1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : 2 * (m : ℝ) * δ ≤ ε := by
    calc
      _ ≤ 2 * ((m : ℝ) + 1) * δ := by gcongr; linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [joint_overlap_small hν m hγ hd] with x hx
  intro hb
  have ha : ‖poleAt x‖ < 1 := by rwa [norm_neg] at hb
  refine (joint_ent_bound hν m hγ ha hb (hx hb)).trans (add_le_add le_rfl ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (exp_pos _).le

end Thermal.Stability.Rate
