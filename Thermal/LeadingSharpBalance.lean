/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingRoughPrice

@[expose] public section

/-!
# Preserving the retained entropy in the price of an event
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {p γ F G H J R B M T Z : ℝ}

private theorem priced_component (hp : 0 < p) (hq : p < 1)
    (hg : γ ≤ 1) (hR : 0 ≤ R) (hJ : 0 ≤ J) (hm : M ≤ H)
    (he : F = (1 - p) * G + p * R - binEntropy p + γ * p * (1 - p) * B +
      (1 - γ) * ((1 - p) * H + p * J)) {C : ℝ}
    (hc : -log Z ≤ R + γ * (B + C) + (1 - γ) * J) :
    (1 - p) * (G + (1 - γ) * M - p * log Z) ≤
      F + binEntropy p + γ * C * p * (1 - p) := by
  have ha := sub_nonneg.mpr hq.le
  have hb := sub_nonneg.mpr hg
  have h := mul_le_mul_of_nonneg_left hc (mul_nonneg hp.le ha)
  linarith only [he, h, mul_nonneg (sq_nonneg p) hR,
    mul_le_mul_of_nonneg_left hm (mul_nonneg hb ha),
    mul_nonneg hb (mul_nonneg (sq_nonneg p) hJ)]

/-- Binary entropy and the threshold normalization leave a vanishing price per
discarded particle of probability mass. -/
def priceRemainder (p T : ℝ) := (binEntropy p + p * T) / (1 - p)

theorem sharp_balance (hp : 0 < p) (hq : p < 1) (hz : 0 < Z) (hf : F ≤ T)
    (hg : γ ≤ 1) (hR : 0 ≤ R) (hJ : 0 ≤ J) (hm : M ≤ H)
    (he : F = (1 - p) * G + p * R - binEntropy p + γ * p * (1 - p) * B +
      (1 - γ) * ((1 - p) * H + p * J)) {C : ℝ}
    (hc : -log Z ≤ R + γ * (B + C) + (1 - γ) * J) :
    G - F + (1 - γ) * M ≤ exp T * Z + p * (priceRemainder p T + γ * C) := by
  have ht := sub_pos.mpr hq
  have h := priced_component hp hq hg hR hJ hm he hc
  have hb : binEntropy p ≤ -p * log p + p := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
    linarith only [self_sub_one_le_mul_log ht.le]
  have hy := entropy_charge T hp hz
  rw [log_div hp.ne' hz.ne'] at hy
  have hx : binEntropy p + p * T + p * log Z ≤ exp T * Z := by
    linarith only [hy, hb]
  have ha : (1 - p) * priceRemainder p T = binEntropy p + p * T :=
    mul_div_cancel₀ _ ht.ne'
  apply le_of_mul_le_mul_left _ ht
  linarith only [h, mul_le_mul_of_nonneg_left hf hp.le,
    mul_le_mul_of_nonneg_left hx ht.le, congrArg (p * ·) ha]

end Thermal.Stability.Rate.Leading
