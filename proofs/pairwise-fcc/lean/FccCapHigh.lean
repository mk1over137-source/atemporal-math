module

public import FccCapData

/-! Affine upper bounds on the quadratic mass in the rescaled Musin cap. -/

public section

namespace Kissing3D

/-- To the right of the quadratic's vertex, a nonpositive value of G bounds q above. -/
private theorem capClamp {s q f : ℝ} (h : capCondition s q)
    (hd : 1 ≤ 4 * (41/100) * (59/100*s + 41/100*f))
    (hf : f + s^2 ≤ 2 * (59/100*s + 41/100*f)^2) : q ≤ f := by
  by_contra! hq
  unfold capCondition at h
  have ht := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hq.le)
  linarith only [h, hf, ht, sq_pos_of_pos (sub_pos.mpr hq)]

/-- The first affine bound, from the left endpoint to 1.34. -/
theorem capFirst {s q : ℝ} (h₁ : 1 ≤ s) (h₂ : s ≤ 134/100) (h : capCondition s q) :
    q ≤ 1 - 27/100*(s-1) := by
  apply capClamp h
  · linarith only [h₁]
  · linarith only [h₁, h₂, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- Above 2 the affine comparison q ≤ s/2 would contradict the moment bound. -/
private theorem capCeiling {s q : ℝ} (h₂ : s^2 ≤ 4*q) (h : capCondition s q) : s ≤ 2 := by
  by_contra! hs
  have hq : q ≤ s/2 := by
    apply capClamp h
    · linarith only [hs]
    · linarith only [hs, sq_nonneg (s-2)]
  linarith only [h₂, hq, hs, sq_nonneg (s-2)]

/-- The two remaining affine bounds and the corresponding majorant estimates. -/
theorem capHigh {s q a : ℝ} (h₁ : 134/100 ≤ s) (h₂ : s^2 ≤ 4*q) (h : capCondition s q)
    (hm : a ≤ 34/10*q - 2/10*s + 4*(17/1000))
    (ht : a ≤ 4*q - 74/100*s + 4*(81/1000)) : a ≤ 2889/1000 := by
  rcases le_total s (170/100) with hs | hs
  · have hq : q ≤ 9075/10000 + 4/100*(s-134/100) := by
      apply capClamp h
      · linarith only [h₁]
      · linarith only [h₁, hs, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hs)]
    linarith only [hm, hq, h₁]
  · have hh := capCeiling h₂ h
    have hq : q ≤ 922/1000 + 16/100*(s-170/100) := by
      apply capClamp h
      · linarith only [hs]
      · linarith only [hs, hh, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hh)]
    linarith only [ht, hq, hs]

end Kissing3D
