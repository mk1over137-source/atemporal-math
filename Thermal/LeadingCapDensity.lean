/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapBound

@[expose] public section

/-!
# Circular densities and singular majorants on a fixed product space
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

open Morris

variable {n m : ℕ} {γ g : ℝ}

/-- Separate the mass constant from the Vandermonde factor. -/
theorem sharp_formula (hγ : 0 < γ) (x : Fin n → Circle) :
    Sharp.P n γ x = chordProduct x ^ (2 * γ) / (normalizer n γ * (2 * π) ^ n) := by
  have hp := normalizer_pos n hγ
  have he : exp (angleCost n γ) = ((2 * π) ^ γ) ^ n * normalizer n γ := by
    change exp (γ * n * log (2 * π) + log (normalizer n γ)) = _
    rw [exp_add, exp_log hp, Real.rpow_def_of_pos two_pi_pos, ← Real.exp_natCast_mul,
      show γ * n * log (2 * π) = n * (log (2 * π) * γ) by ring]
  rw [Sharp.P, exp_neg, he, div_eq_mul_inv _ (((2 * π) ^ (1 - γ)) ^ n), ← mul_inv,
    mul_right_comm _ (normalizer n γ), ← mul_pow,
    ← Real.rpow_add two_pi_pos, add_sub_cancel, Real.rpow_one]
  ring

theorem normalizer_continuous (n : ℕ) (hg : 0 < g) :
    ContinuousAt (normalizer n) g := by
  have hl := (Real.hasDerivAt_Gamma_of_pos (show 0 < 1 + g * n by positivity)).continuousAt
  have hr := (Real.hasDerivAt_Gamma_of_pos (show 0 < 1 + g by positivity)).continuousAt
  have hl' := hl.comp_of_eq (show ContinuousAt (fun r : ℝ => 1 + r * n) g by fun_prop) rfl
  have hr' := hr.comp_of_eq (show ContinuousAt (fun r : ℝ => 1 + r) g by fun_prop) rfl
  exact hl'.div (hr'.pow n)
    (pow_pos (Gamma_pos_of_pos (show 0 < 1 + g by positivity)) n).ne'

theorem sharp_tendsto (hg : 0 < g) {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 g))
    (x : Fin n → Circle) : Tendsto (fun k => Sharp.P n (γ k) x) atTop (𝓝 (Sharp.P n g x)) := by
  rw [sharp_formula hg]
  have hc := ((normalizer_continuous n hg).tendsto.comp hγ).mul_const ((2 * π) ^ n)
  refine ((tendsto_const_nhds.rpow (hγ.const_mul 2) (Or.inr (by positivity))).div hc
    (mul_pos (normalizer_pos n hg) (pow_pos two_pi_pos n)).ne').congr' ?_
  filter_upwards [hγ.eventually (eventually_gt_nhds hg)] with k hk
  exact (sharp_formula hk x).symm

theorem sharp_bound (n : ℕ) (hg : 0 < g) (hl : g < 1 / 2)
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 g)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ x : Fin n → Circle, Sharp.P n (γ k) x ≤ C := by
  have hm := normalizer_pos n hg
  have hc := (normalizer_continuous n hg).tendsto.comp hγ
  have hd : Continuous (fun x : Fin n → Circle => chordProduct x) :=
    continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      (continuous_apply i).dist (continuous_apply j)
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max B 1 / (normalizer n g / 2 * (2 * π) ^ n), by positivity, ?_⟩
  filter_upwards [hc.eventually (eventually_gt_nhds (half_lt_self hm)),
    hγ.eventually (eventually_gt_nhds hg), hγ.eventually (eventually_lt_nhds hl)]
    with k hk hk₀ hk₁ x
  rw [sharp_formula hk₀]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · rcases le_or_gt (chordProduct x) 1 with h | h
    · exact (rpow_le_one (chordProduct_nonneg x) h
        (show 0 ≤ 2 * γ k by positivity)).trans (le_max_right _ _)
    · apply le_trans (rpow_le_rpow_of_exponent_le h.le (show 2 * γ k ≤ 1 by linarith))
      rw [rpow_one]
      exact ((le_abs_self _).trans (hb x (mem_univ _))).trans (le_max_left _ _)
  · exact mul_le_mul_of_nonneg_right hk.le (by positivity)

end Thermal.Stability.Rate.Leading.Cap
