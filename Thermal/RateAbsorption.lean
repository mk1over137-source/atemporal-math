/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateStatement

@[expose] public section

/-!
# Absorption for the entropy tail
-/

open Real

noncomputable section

namespace Thermal.Stability.Rate

private theorem width_le_scale (γ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    width x ≤ scale γ x := by
  unfold scale
  split
  · rename_i h
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right h.le hx]
  split
  · exact le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_right hx)
  · exact le_rfl

/-- Tilt the entropy estimate by a freely chosen linear term. -/
private theorem entropy_tilt (a : ℝ) {p Z : ℝ} (hp : 0 ≤ p) (hZ : 0 ≤ Z)
    (hpZ : 0 < p → 0 < Z) :
    (a + 1) * p ≤ p * log (p / Z) + exp a * Z := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simpa using mul_nonneg (exp_pos a).le hZ
  have hr := div_pos h (hpZ h)
  have ht := log_le_sub_one_of_pos (div_pos (exp_pos a) hr)
  rw [log_div (exp_pos a).ne' hr.ne', log_exp, div_div_eq_mul_div] at ht
  have hm := mul_le_mul_of_nonneg_right ht h.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ h.ne', one_mul] at hm
  linarith only [hm]

/-- Scale the first argument in weighted AM-GM to prescribe the coefficient of s. -/
private theorem mixed_bound {γ c D : ℝ} (hγ : 0 < γ) (hγ' : γ < 1)
    (hc : 0 < c) (hD : 0 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ d s : ℝ, 0 ≤ d → 0 ≤ s →
      D * (d ^ γ * s ^ (1 - γ)) ≤ K * d + c * s := by
  let k := (D / c) ^ γ⁻¹
  have hk : 0 < k := rpow_pos_of_pos (div_pos hD hc) _
  have hkg : k ^ γ = D / c := rpow_inv_rpow (div_pos hD hc).le hγ.ne'
  refine ⟨c * k, mul_pos hc hk, ?_⟩
  intro d s hd hs
  have hkd := mul_nonneg hk.le hd
  have h := geom_mean_le_arith_mean2_weighted hγ.le (sub_nonneg.mpr hγ'.le) hkd hs
    (by ring)
  calc
    D * (d ^ γ * s ^ (1 - γ)) = c * ((k * d) ^ γ * s ^ (1 - γ)) := by
      rw [mul_rpow hk.le hd, hkg]
      field_simp
    _ ≤ c * (k * d + s) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact h.trans (add_le_add (mul_le_of_le_one_left hkd hγ'.le)
        (mul_le_of_le_one_left hs (sub_le_self _ hγ.le)))
    _ = c * k * d + c * s := by rw [mul_add, mul_assoc]

/-- The tilted entropy bound keeps a full copy of p after paying for the mixed term. -/
theorem absorption_proved : ∀ γ : ℝ, 0 < γ → γ < 1 → absorption γ := by
  intro γ hγ hγ' c C hc hC
  have hD := mul_pos (exp_pos (C + c)) hC
  obtain ⟨K, hK, young⟩ := mixed_bound hγ hγ' hc hD
  refine ⟨C + K + exp (C + c) * C, add_pos (add_pos hC hK) hD, ?_⟩
  rintro x g H p Z hx hg ⟨hH, hp, hZ, hpZ, cost, cap⟩
  have tilt := entropy_tilt (C + c) hp hZ hpZ
  have cap' := mul_le_mul_of_nonneg_left cap (exp_pos (C + c)).le
  have mixed := young (width x) (H + p) (exp_pos _).le (add_nonneg hH hp)
  have small := mul_le_mul_of_nonneg_left
    (width_le_scale γ (zero_le_one.trans hx)) (add_pos hC hK).le
  have both : g + p ≤ (C + K + exp (C + c) * C) * scale γ x := by
    linarith only [cost, tilt, cap', mixed, small]
  exact ⟨(le_add_of_nonneg_right hp).trans both, (le_add_of_nonneg_left hg.le).trans both⟩

end Thermal.Stability.Rate
