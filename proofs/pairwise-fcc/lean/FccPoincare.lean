module

public import FccPoincareMean
import FccLineAverage

/-! P20. Poincaré on a ball for a continuous map with a finite affine cover. -/

public section

open MeasureTheory Metric

namespace Fcc

/-- The factor 32 comes from the squared diameter and the change of variables
in dimension three. The gradient integrability premise in the target is redundant. -/
theorem poincareProof : ballPoincare := by
  refine ⟨32, by norm_num, ?_⟩
  intro a t u R ht h _
  obtain ⟨d, M, hd, hn, hb, ha, hc⟩ := slopeData h R
  have hM (z : Point) : ‖d z‖ ≤ M := by
    rw [Real.norm_of_nonneg (hn z)]
    exact hb z
  obtain ⟨hi, hj, hG⟩ := lineAverageBound a (t := t) hd hn hb
  obtain ⟨hu, hf, hH⟩ :=
    displacementBound (C := 4 * t ^ 2) R h hi hj (lineEnergy hc hd hM)
  refine ⟨hu, hf, ?_⟩
  have hp : 0 < volume.real (ball a t) :=
    ENNReal.toReal_pos (measure_ball_pos volume a ht).ne' measure_ball_ne_top
  apply (mul_le_mul_iff_right₀ hp).mp
  refine hH.trans ((mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 4 * t ^ 2)).trans ?_)
  rw [integral_congr_ae ha]
  exact le_of_eq (by ring)

end Fcc
