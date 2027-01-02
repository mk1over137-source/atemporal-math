/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBranchMean

@[expose] public section

/-!
# A lower bound on the gain from the singleton

Both angular densities have a common positive floor. The elementary
bound below charges half that floor to the first component alone.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {p q k d : ℝ} {a b : ℂ} {m : ℕ}

theorem singleton_gain (hk : 0 < k) (hp : k ≤ p) (hq : k ≤ q) :
    k / 2 ≤ p * log ((p + q) / p) := by
  have h := hk.trans_le hp
  have g := hk.trans_le hq
  have he := one_sub_inv_le_log_of_pos (div_pos (add_pos h g) h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he h.le)
  rw [inv_div]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hp g.le, mul_le_mul_of_nonneg_right hq h.le]

/-- The logarithmic gain at the distinguished position. -/
def poolGain (m : ℕ) (a b : ℂ) (z : Circle) :=
  log (pool m a b z / poissonP a z)

theorem poolGain_continuous (m : ℕ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Continuous (poolGain m a b) :=
  ((pool_continuous m ha hb).div (poissonP_continuous ha) (fun z => (poissonP_pos ha z).ne')).log
    (fun z => (div_pos (pool_pos m ha hb z) (poissonP_pos ha z)).ne')

theorem poolGain_lower (hm : 1 ≤ m) (hd : 0 < d) (hg : d ≤ 1) (z : Circle) :
    d / (16 * π) ≤ poissonP (-south d) z * poolGain m (-south d) (south d) z := by
  have he : d / (8 * π) ≤ poissonP (south d) z := by
    simpa only [poissonP_reflect, neg_neg] using first_density_lower hd hg (-z)
  have hk : 0 < d / (8 * π) := by positivity
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb := he.trans (le_mul_of_one_le_left (hk.le.trans he) hm')
  rw [poolGain, pool_eq, show d / (16 * π) = d / (8 * π) / 2 by ring]
  exact singleton_gain hk (first_density_lower hd hg z) hb

theorem poolGain_average {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
    (hm : 1 ≤ m) (hd : 0 < d) (hg : d ≤ 1) :
    d / 8 ≤ ∫ z, poissonP (-south d) z * poolGain m (-south d) (south d) z ∂ν := by
  have hb := south_interior hd hg
  have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
  have hi := ((poissonP_continuous ha).mul (poolGain_continuous m ha hb)).integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  refine le_trans ?_ (integral_mono (integrable_const _) hi (poolGain_lower hm hd hg))
  rw [integral_const, smul_eq_mul, hν]
  exact le_of_eq (by field_simp; ring)

end Thermal.Stability.Rate
