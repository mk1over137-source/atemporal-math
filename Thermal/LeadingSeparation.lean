/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTemperature

@[expose] public section

/-!
# A uniform lower bound from exponent two
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {n : ℕ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]

private theorem weight_compare {x B : ℝ} (hx : 0 ≤ x) (hb : 1 ≤ B) (h : x ^ 2 ≤ B)
    (hγ : 0 < γ) (hg : γ < 1) : x ^ (2 * (1 : ℝ)) ≤ B * x ^ (2 * γ) := by
  rw [mul_one, Real.rpow_two]
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (zero_le_one.trans hb) (Real.rpow_nonneg le_rfl _)
  rcases le_total x 1 with ht | ht
  · rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_ge hx ht (by linarith : 2 * γ ≤ 2)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hx.le _) hb)
  exact h.trans (le_mul_of_one_le_right (zero_le_one.trans hb)
    (Real.one_le_rpow ht (by positivity)))

/-- One lower frame bound controls all interior exponents. -/
theorem separation_uniform (ν : Measure Circle) [ν.IsHaarMeasure] (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ v : Circle → ℂ, Continuous v →
      c * (∫ z, ‖v z‖ ^ 2 ∂ν) ≤
        ∫ x : Fin n → Circle, chordProduct x ^ (2 * γ) * ‖∑ i, v (x i)‖ ^ 2
          ∂Measure.pi (fun _ => ν) := by
  obtain ⟨d,hd,h⟩ := sum_separation ν hn zero_le_one
  have hc : Continuous (fun z : Fin n → Circle => chordProduct z ^ 2) :=
    (show Continuous (chordProduct (n := n) (X := Circle)) from continuous_finsetProd _
      fun i _ => continuous_finsetProd _ fun j _ =>
        (continuous_apply i).dist (continuous_apply j)).pow _
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let B := max (1 : ℝ) D
  have hb : 1 ≤ B := le_max_left _ _
  have hp := zero_lt_one.trans_le hb
  refine ⟨d / B, div_pos hd hp, ?_⟩
  intro γ hγ hg v hv
  rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm _ B]
  refine (h v hv).trans ?_
  rw [← integral_const_mul]
  have ht : Continuous (fun x : Fin n → Circle => ‖∑ i, v (x i)‖ ^ 2) := by fun_prop
  apply integral_mono
  · exact ((Weighted.continuous_weight zero_le_one).mul ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (((Weighted.continuous_weight hγ.le).mul ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  intro x
  dsimp only
  rw [← mul_assoc]
  have hu := (le_abs_self _).trans ((hD x (mem_univ _)).trans (le_max_right 1 D))
  exact mul_le_mul_of_nonneg_right (weight_compare (chordProduct_nonneg x) hb hu hγ hg)
    (sq_nonneg _)

end Thermal.Stability.Rate.Leading
