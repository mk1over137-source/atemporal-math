module

public import FccEstimates
import Mathlib.Analysis.MeanInequalitiesPow

/-! P38. Transfer the separated surface estimate through deletion of core violations. -/

public section

namespace Fcc

private theorem deletion_power (n m : ℕ) :
    ((n : ℝ) + m) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) + m := by
  refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity)
    (by norm_num) (by norm_num)).trans (add_le_add_right ?_ _)
  rcases m with _ | k
  · simp [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)]
  · exact Real.rpow_le_self_of_one_le (by norm_cast; omega) (by norm_num)

private theorem surface_cost {α : ℝ} (L : ℝ) (Y : Finset Point) (hα : α ≤ 1 / 10)
    (h : (1 - α) ^ 2 * (Y.card : ℝ) ^ ((2 : ℝ) / 3) / 4 ≤ missing α Y) :
    (Y.card : ℝ) ^ ((2 : ℝ) / 3) / 5 ≤
      missing α Y + Real.sqrt α * hexCount α L Y + strain α Y := by
  have hh : 0 ≤ hexCount α L Y := by
    refine Finset.sum_nonneg fun x _ => ?_
    simp only [hexType]
    split <;> norm_num
  have hq : 0 ≤ strain α Y := by
    unfold strain
    positivity
  have hb : 4 / 5 ≤ (1 - α) ^ 2 := by nlinarith [sq_nonneg α]
  have ht := mul_le_mul_of_nonneg_right hb
    (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) Y.card) ((2 : ℝ) / 3))
  exact le_trans (by linarith : (Y.card : ℝ) ^ ((2 : ℝ) / 3) / 5 ≤ missing α Y)
    ((le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg α) hh)).trans
      (le_add_of_nonneg_right hq))

/-- Conditional P38 deduction from pruning, the separated surface count and coercivity. -/
theorem lowerFromEstimates (hp : pruningClaim) (hs : surfaceClaim)
    (hc : coerciveClaim) : lowerClaim := by
  intro κ hk
  obtain ⟨a, _, ha, _, hp'⟩ := hp κ hk
  obtain ⟨b, hb, hs'⟩ := hs
  obtain ⟨L, _, hL⟩ := hc
  obtain ⟨d, c, hd, hpos, hc'⟩ := hL κ hk
  let t := min (c / 5) 1
  have ht : 0 < t := lt_min (by positivity) one_pos
  refine ⟨min a (min b d), t, lt_min ha (lt_min hb hd), ht, ?_⟩
  intro α hα hsmall V hV X hX
  obtain ⟨h, hten⟩ := lt_min_iff.mp hsmall
  obtain ⟨h₁, h₂₃⟩ := lt_min_iff.mp h
  obtain ⟨h₂, h₃⟩ := lt_min_iff.mp h₂₃
  obtain ⟨Y, hYX, hY, hy, hdel⟩ := ((hp' α hα (lt_min h₁ hten) V hV).2 X hX).2
  obtain ⟨hdef, hmiss⟩ := hs' α hα (lt_min h₂ hten) Y hY hy
  have hcost := surface_cost L Y hten.le (hdef.trans hmiss)
  have he := hc' α hα (lt_min h₃ hten) V hV Y hY hy
  have hsize := Finset.card_le_card hYX
  have hm : (0 : ℝ) ≤ X.card - (Y.card : ℝ) := sub_nonneg.mpr (by exact_mod_cast hsize)
  have hpow := deletion_power Y.card (X.card - Y.card)
  rw [Nat.cast_sub hsize, add_sub_cancel] at hpow
  refine le_trans ?_ hdel
  refine (mul_le_mul_of_nonneg_left hpow ht.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hcost hpos.le).trans he
  · refine (mul_le_of_le_one_left hm (min_le_right _ _)).trans ?_
    exact le_div_self hm (by positivity) (by linarith)

end Fcc
