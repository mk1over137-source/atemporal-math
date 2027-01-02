/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameLaw

@[expose] public section

/-!
# The first moment of the retained pair
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

theorem pairFit.first_bound {ν : Measure Circle} [ν.IsHaarMeasure]
    {a b : ℂ} {m : ℕ} {u : Circle → ℝ} {H : ℝ}
    (h : pairFit ν m u a b H) (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hH : H ≤ 1 / 64) :
    ‖(∫ z, u z • (z : ℂ) ∂ν) - conj (a + m * b)‖ ≤ (m + 1 : ℝ) / 4 := by
  obtain ⟨f, g, df, dg, hf, hg, he, hh⟩ := h
  have hf' := fit_pinsker hν Nat.one_pos ha df (by simpa using hf)
  have hg' := fit_pinsker hν hm hb dg hg
  simp only [Nat.cast_one, one_mul, mul_one] at hf'
  obtain ⟨hl, hr⟩ := component_prices hm hf' hg' hh hH
  have hs := component_mean hν ha 1 df
  simp only [Nat.cast_one, one_mul] at hs
  have ht := component_mean hν hb m dg
  have hu : (∫ z, u z • (z : ℂ) ∂ν) =
      (∫ z, f z • (z : ℂ) ∂ν) + ∫ z, g z • (z : ℂ) ∂ν := by
    rw [← integral_add df.first_int dg.first_int]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz, add_smul]
  rw [hu, map_add, map_mul, map_natCast, add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  linarith only [hs, hl, ht, hr]
end Thermal.Stability.Rate
