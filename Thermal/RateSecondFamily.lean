/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGainBound

@[expose] public section

/-!
# A linear gap for the unrestricted mixture

The ambiguity is negligible on the width scale, while the first
coordinate supplies a positive multiple of the width.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {γ x : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]
  (hν : ν.real Set.univ = 2 * π)

include hν

theorem joint_deficit_tail (hm : 1 ≤ m) (i : Fin (m + 1)) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : 0 ≤ x) (hb : ‖-poleAt x‖ < 1) :
    deficit ν γ (joint i (poleAt x) hb γ) (pool m (poleAt x) (-poleAt x)) ≤
      threshold (m + 1) γ + log (m + 1 : ℕ) - (1 - γ) * (width x / 8) := by
  have hu : width x ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h := joint_deficit_linear (d := width x) hν hm i hγ hg (exp_pos _) hu hb
  rw [show -south (width x) = poleAt x by exact neg_neg _] at h
  exact h

theorem mixture_gap (hm : 1 ≤ m) (hγ : 0 ≤ γ) (hg : γ < 1) :
    ∀ᶠ x in atTop, ∀ hb : ‖-poleAt x‖ < 1,
      (1 - γ) / 16 * width x ≤ threshold (m + 1) γ -
        deficit ν γ (mixture (fun i : Fin (m + 1) => joint i (poleAt x) hb γ))
          (pool m (poleAt x) (-poleAt x)) := by
  have hε : 0 < (1 - γ) / 16 := by linarith
  filter_upwards [joint_ent_small hν m hγ hε, eventually_ge_atTop 0] with x he hx
  intro hb
  have hd (i : Fin (m + 1)) := joint_data hν i (poleAt_internal hx) hb hγ
  have h := mixture_deficit_le (Nat.succ_pos m) hd (he hb)
    (fun i => joint_deficit_tail hν hm i hγ hg.le hx hb)
  linarith only [h]

end Thermal.Stability.Rate
