module

public import FccEstimates

/-! P38. Transfer the area bounds to the separated surface count. -/

public section

namespace Fcc

/-- The geometric area chain and the degree estimate imply the surface deficit. -/
theorem surfaceOfArea (ha : areaClaim) (hd : degreeClaim) : surfaceClaim := by
  obtain ⟨a, ha₀, area⟩ := ha
  obtain ⟨d, hd₀, degree⟩ := hd
  refine ⟨min a d, lt_min ha₀ hd₀, ?_⟩
  intro α hα hsmall X hX hsep
  obtain ⟨had, hten⟩ := lt_min_iff.mp hsmall
  obtain ⟨ha', hd'⟩ := lt_min_iff.mp had
  obtain ⟨_, _, hupper, hiso, hlower⟩ := area α hα (lt_min ha' hten) X hX hsep
  refine ⟨?_, (degree α hα (lt_min hd' hten) X hsep).2⟩
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * Real.pi by positivity)
  calc
    _ = 4 * Real.pi * ((1 - α) / 2) ^ 2 * (X.card : ℝ) ^ ((2 : ℝ) / 3) := by ring
    _ ≤ _ := hlower.trans (hiso.trans hupper)

end Fcc
