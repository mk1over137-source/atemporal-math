/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorLaw

@[expose] public section

/-!
# Charging the cost of every changed side
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem switch_pointwise {t : ℝ} (ht : 3 / 4 ≤ t) (ht' : t ≤ 5 / 4)
    (S : Set Circle) (z : Circle) {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (u : Circle → ℝ) :
    let I := Metric.ball (1 : Circle) t
    ((S \ I) ∪ (I \ S)).indicator u z ≤
      (|S.indicator u z - f| + |Sᶜ.indicator u z - g|) +
      2 * (dist z 1 ^ 2 * f + dist z (-1) ^ 2 * g) := by
  intro I
  have hi := abs_nonneg (S.indicator u z - f)
  have hj := abs_nonneg (Sᶜ.indicator u z - g)
  by_cases hw : z ∈ (S \ I) ∪ (I \ S)
  · rw [Set.indicator_of_mem hw]
    rcases hw with ⟨h, k⟩ | ⟨h, k⟩
    · have hs := ht.trans (le_of_not_gt (mt Metric.mem_ball.mpr k))
      have hl := spill_side (r := dist z (-1)) hg hf hs
      rw [Set.indicator_of_mem h]
      linarith only [hl, hj, le_abs_self (u z - f)]
    have hs := dist_triangle (1 : Circle) z (-1)
    rw [opposite_distance, dist_comm 1 z] at hs
    have hdist : 3 / 4 ≤ dist z (-1) := by linarith only [hs, ht', Metric.mem_ball.mp h]
    have hl := spill_side (r := dist z 1) hf hg hdist
    rw [Set.indicator_of_mem (Set.mem_compl k)]
    linarith only [hl, hi, le_abs_self (u z - g)]
  rw [Set.indicator_of_notMem hw]
  positivity
end Thermal.Stability.Rate
