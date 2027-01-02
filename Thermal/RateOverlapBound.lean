/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateExchange

@[expose] public section

/-!
# Distinct labelled branches have negligible overlap

The implicit bound depends only on the fixed count and temperature.
Both branches may have the full interaction within the group.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Topology

variable {m : ℕ} {a b : ℂ} {γ C p q r s ε : ℝ}
  {ν : Measure Circle}

theorem root_compare (hC : 0 ≤ C) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hp : p ≤ C * r) (hs : q ≤ C * s) :
    √(p * q) ≤ C * √(r * s) := by
  refine (sqrt_le_sqrt (mul_le_mul hp hs hq (mul_nonneg hC hr))).trans_eq ?_
  rw [mul_mul_mul_comm, ← sq, sqrt_mul (sq_nonneg _), sqrt_sq hC]

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

include hν

theorem joint_overlap (m : ℕ) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℂ) (hb : ‖b‖ < 1), ‖a‖ < 1 →
      ∀ (i k : Fin (m + 1)), i ≠ k →
      (∫ x, √(joint i a hb γ x * joint k a hb γ x) ∂Measure.pi (fun _ => ν)) ≤
        C * affinity ν a b ^ 2 := by
  obtain ⟨C, hC, bound⟩ := joint_cap m hγ
  refine ⟨C, hC, ?_⟩
  intro a b hb ha i k hne
  rw [← independent_overlap hν ha hb hne, ← integral_const_mul]
  have hj := ((joint_continuous i ha hb hγ).mul (joint_continuous k ha hb hγ)).sqrt
  have hp := ((independent_continuous i ha hb).mul (independent_continuous k ha hb)).sqrt
  refine integral_mono (hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul C) ?_
  exact fun x => root_compare hC.le (joint_nonneg k ha hb γ x) (independent_pos i ha hb x).le
    (bound a b hb ha i x) (bound a b hb ha k x)

theorem joint_overlap_small (m : ℕ) (hγ : 0 ≤ γ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ (hb : ‖-poleAt x‖ < 1) (i k : Fin (m + 1)), i ≠ k →
      (∫ y, √(joint i (poleAt x) hb γ y * joint k (poleAt x) hb γ y)
        ∂Measure.pi (fun _ => ν)) ≤ ε * width x := by
  obtain ⟨C, _, h⟩ := joint_overlap hν m hγ
  have ht := (affinity_sq_limit ν).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hε] with x hx
  intro hb i k hne
  have ha : ‖poleAt x‖ < 1 := by rwa [norm_neg] at hb
  refine (h _ _ hb ha i k hne).trans ?_
  rw [← mul_div_assoc] at hx
  exact (div_le_iff₀ (show 0 < width x from exp_pos _)).mp hx.le

end Thermal.Stability.Rate
