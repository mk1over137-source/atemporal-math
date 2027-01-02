/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingOverflow

@[expose] public section

/-!
# Power comparison with a prescribed small coefficient
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {a D ε : ℝ}

/-- The constant depends on a lower bound for the exponent. -/
theorem varying_young (ha : 0 < a) (hD : 0 < D) (he : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ {γ u v : ℝ}, a ≤ γ → γ ≤ 1 → 0 ≤ u → 0 ≤ v →
      D * (u ^ γ * v ^ (1 - γ)) ≤ A * u + ε * v := by
  let k := (1 + D / ε) ^ a⁻¹
  have hp := div_pos hD he
  have hk : 1 ≤ k := one_le_rpow (by linarith only [hp]) (by positivity)
  have hk' := zero_lt_one.trans_le hk
  refine ⟨ε * k, mul_pos he hk', ?_⟩
  intro γ u v hγ hg hu hv
  have hs : D ≤ ε * k ^ γ := by
    have h : k ^ a = 1 + D / ε := rpow_inv_rpow (by positivity) ha.ne'
    have hr := rpow_le_rpow_of_exponent_le hk hγ
    rw [h] at hr
    rw [mul_comm ε, ← div_le_iff₀ he]
    linarith only [hr]
  have ht := ha.le.trans hγ
  have hq := sub_nonneg.mpr hg
  have hi := mul_nonneg hk'.le hu
  calc
    _ ≤ ε * k ^ γ * (u ^ γ * v ^ (1 - γ)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = ε * ((k * u) ^ γ * v ^ (1 - γ)) := by rw [mul_rpow hk'.le hu]; ring
    _ ≤ ε * (k * u + v) := mul_le_mul_of_nonneg_left
      ((geom_mean_le_arith_mean2_weighted ht hq hi hv (by ring)).trans
        (add_le_add (mul_le_of_le_one_left hi hg)
          (mul_le_of_le_one_left hv (sub_le_self _ ht)))) he.le
    _ = _ := by ring

/-- Compare at a fixed intermediate exponent without dividing by a density. -/
theorem between_powers {b γ u v : ℝ} (hb : 0 ≤ b) (hg : b ≤ γ) (hg' : γ ≤ 1)
    (hb' : b < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let t := (γ - b) / (1 - b)
    u ^ γ * v ^ (1 - γ) = u ^ t * (u ^ b * v ^ (1 - b)) ^ (1 - t) := by
  intro t
  have hp := sub_pos.mpr hb'
  have ht : t ≤ 1 := (div_le_one hp).mpr (by linarith only [hg'])
  have h₁ : t + b * (1 - t) = γ := by unfold t; field_simp; ring
  have h₂ : (1 - b) * (1 - t) = 1 - γ := by unfold t; field_simp; ring
  rw [mul_rpow (rpow_nonneg hu _) (rpow_nonneg hv _), ← rpow_mul hu, ← rpow_mul hv,
    ← mul_assoc, ← rpow_add_of_nonneg hu (div_nonneg (sub_nonneg.mpr hg) hp.le)
      (mul_nonneg hb (sub_nonneg.mpr ht)), h₁, h₂]

end Thermal.Stability.Rate.Leading
