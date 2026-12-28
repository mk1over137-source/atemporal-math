import FccMesh
import Mathlib.Analysis.Real.Pi.Bounds

/-! The numerical slack in the two-exit argument suffices for the factor one quarter. -/

namespace Fcc

/-- Comparison of the two constants after cubing the projection estimate. -/
private theorem grid_slack {s N : ℝ} (hs : 0 < s) (hn : 0 < N) :
    (201^2 * (s^2 * N^((2:ℝ)/3) / 4))^3 <
      8 * (100^3 * (3*N/4) * 3 * s^3 / 6)^2 := by
  have hr : (N^((2:ℝ)/3))^3 = N^2 := by
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  calc
    _ = (201^2 / 4 : ℝ)^3 * (s^6 * (N^((2:ℝ)/3))^3) := by ring
    _ < 8 * (100^3 * (3/4) * 3 / 6 : ℝ)^2 * (s^6 * N^2) := by
      rw [hr]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- A quarter of the projected surface scale is already too small for the deficit. -/
theorem surfaceFromCloud {s N d k : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hn : 1 ≤ N)
    (hd : 0 ≤ d) (hlo : 100^3 * (N-d) * Real.pi * s^3 / 6 ≤ k)
    (hhi : 8 * k^2 ≤ (201^2 * d)^3) :
    s^2 * N^((2:ℝ)/3) / 4 ≤ d := by
  by_contra! h
  have hN : 0 < N := by linarith
  have hpow : N^((2:ℝ)/3) ≤ N :=
    Real.rpow_le_self_of_one_le hn (by norm_num)
  have hsmall : 3 * N / 4 ≤ N - d := by
    have hle : s^2 * N^((2:ℝ)/3) ≤ 1 * N :=
      mul_le_mul (by nlinarith : s^2 ≤ 1) hpow (by positivity) one_pos.le
    linarith
  have hlow : 100^3 * (3*N/4) * 3 * s^3 / 6 ≤ k := by
    have hNd : 0 ≤ N - d := by linarith
    refine le_trans ?_ hlo
    gcongr
    exact Real.pi_gt_three.le
  have hhigh : (201^2 * d)^3 ≤ (201^2 * (s^2 * N^((2:ℝ)/3) / 4))^3 := by
    gcongr
  apply (not_le.mpr (grid_slack hs hN))
  exact le_trans (by gcongr) (hhi.trans hhigh)

end Fcc

