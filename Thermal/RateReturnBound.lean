/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnIdentity

@[expose] public section

/-!
# Combining three energy bounds with a single coefficient
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem energy_recombine {U V D x p A B C R : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hq : p ≤ 1 / 2) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hu : U ≤ x + A) (hv : 2 * V ≤ B + C * x) (hd : p ^ 2 * D ≤ p * R) :
    (1 - 2 * p) * U + 2 * p * V + p ^ 2 * D ≤ x + (A + B + C + R) * (1 + p * x) := by
  have hl : (1 - 2 * p) * U ≤ x + A :=
    (mul_le_mul_of_nonneg_left hu (by linarith only [hq] : 0 ≤ 1 - 2 * p)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith only [hp]))
  have he : p ≤ 1 := by linarith only [hq]
  have hi : p * (B + R) ≤ B + R := mul_le_of_le_one_left (by positivity) he
  have hz : 0 ≤ (A + B + R) * (p * x) := by positivity
  linarith only [hl, mul_le_mul_of_nonneg_left hv hp, hd, hi, hc, hz]

/-- Fixed coefficient for the return to the original density. -/
def returnCost (N A K R : ℝ) :=
  (A + 2 * N * K) + 2 * N * (N * log 32768 + K) + 2 * N ^ 2 + R

theorem returnCost_pos {N A K R : ℝ} (hn : 0 < N) (ha : 0 < A) (hk : 0 < K) (hr : 0 < R) :
    0 < returnCost N A K R := by
  have hl : 0 < log 32768 := log_pos (by norm_num)
  unfold returnCost
  positivity
end Thermal.Stability.Rate
