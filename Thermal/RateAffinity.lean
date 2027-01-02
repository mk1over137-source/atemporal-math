/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateHellinger

@[expose] public section

/-!
# Opposite Poisson affinities

A single affinity is little-o of the square root of the width.
Consequently its square is negligible on the scale of the width.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Topology

variable {u v p q d : ℝ} {z : Circle}

theorem scaled_product (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q)
    (he : p ≤ 3 * d / u ^ 2) (hf : q ≤ 3 * d / v ^ 2) :
    p * q / d ≤ 9 / (u ^ 2 * v ^ 2) * d := by
  rw [div_le_iff₀ hd]
  refine (mul_le_mul he hf hq (by positivity)).trans_eq ?_
  field_simp
  ring

theorem scaledRoot_point (hz : z ≠ 1) (hw : z ≠ -1) :
    Tendsto (fun x => scaledRoot (width x) z) atTop (𝓝 0) := by
  let C := 9 / (dist z 1 ^ 2 * dist z (-1) ^ 2)
  have h0 := (width_zero.const_mul C).sqrt
  rw [mul_zero, sqrt_zero] at h0
  refine squeeze_zero' (Eventually.of_forall fun _ => sqrt_nonneg _) ?_ h0
  filter_upwards [width_zero.eventually_lt_const one_half_pos] with x hx
  have hd : 0 < width x := exp_pos _
  have hb := south_interior hd (by linarith)
  exact sqrt_le_sqrt (scaled_product hd (dist_pos.mpr hz) (dist_pos.mpr hw)
    (poissonP_pos hb z).le (north_majorants hd hx.le hz).1 (south_majorants hd hx.le hw).1)

/-- Affinity of two Poisson densities using their common base measure. -/
def affinity (ν : Measure Circle) (a b : ℂ) :=
  ∫ z, √(poissonP a z * poissonP b z) ∂ν

variable (ν : Measure Circle) [ν.IsHaarMeasure]

theorem scaledRoot_limit :
    Tendsto (fun x => ∫ z, scaledRoot (width x) z ∂ν) atTop (𝓝 0) := by
  let _ := Weighted.haar_nullSingleton ν
  have he : (0 : ℝ) = ∫ _z : Circle, (0 : ℝ) ∂ν := by simp
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => 3 * (halfChord 1 z + halfChord (-1) z)) ?_ ?_
    (((halfChord_int ν 1).add (halfChord_int ν (-1))).const_mul _) ?_
  · filter_upwards [width_zero.eventually_lt_const zero_lt_one] with x hx
    exact (scaledRoot_measurable (exp_pos _) hx.le).aestronglyMeasurable
  · filter_upwards [width_zero.eventually_lt_const one_half_pos] with x hx
    filter_upwards [ν.ae_ne 1, ν.ae_ne (-1)] with z hz hw
    exact scaledRoot_bound (exp_pos _) hx.le hz hw
  filter_upwards [ν.ae_ne 1, ν.ae_ne (-1)] with z hz hw
  exact scaledRoot_point hz hw

theorem affinity_div_sqrt :
    Tendsto (fun x => affinity ν (poleAt x) (-poleAt x) / √(width x)) atTop (𝓝 0) := by
  apply (scaledRoot_limit ν).congr'
  filter_upwards [eventually_ge_atTop 0] with x hx
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  rw [affinity, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hp := mul_pos (poissonP_pos ha z) (poissonP_pos hb z)
  dsimp only
  rw [← sqrt_div hp.le]
  simp only [scaledRoot, south, neg_neg, poleAt]

theorem affinity_sq_limit :
    Tendsto (fun x => affinity ν (poleAt x) (-poleAt x) ^ 2 / width x) atTop (𝓝 0) := by
  have h := (affinity_div_sqrt ν).pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  apply h.congr
  intro x
  rw [div_pow, sq_sqrt (show 0 ≤ width x from (exp_pos _).le)]

end Thermal.Stability.Rate
