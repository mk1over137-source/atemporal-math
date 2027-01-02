/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialTilt

@[expose] public section

/-!
# One-point belt bound with the two exact mass coefficients
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {γ x δ : ℝ} {s : Circle → ℝ}

private theorem belt_powers (m : ℕ) (hx : 0 ≤ x) (hγ : 1 / 2 ≤ γ) (hg : γ ≤ 1)
    (hs : ∀ z, 0 ≤ s z) {z : Circle} (hz : z ∈ beltG δ) :
    0 ≤ (balancedA x z ^ γ + balancedC m x z ^ γ) * s z ^ (1 - γ) ∧
    (balancedA x z ^ γ + balancedC m x z ^ γ) * s z ^ (1 - γ) ≤
      γ * trialTilt m γ x δ z + (1 - γ) * s z := by
  classical
  have ha : 0 ≤ balancedA x z := (poissonP_pos (poleAt_internal hx) z).le
  have hc : 0 ≤ balancedC m x z :=
    mul_nonneg (Nat.cast_nonneg _) (poissonP_pos (by rw [norm_neg]; exact poleAt_internal hx) z).le
  have hp := add_nonneg (rpow_nonneg ha γ) (rpow_nonneg hc γ)
  have hu := one_half_pos.trans_le hγ
  refine ⟨mul_nonneg hp (rpow_nonneg (hs z) _), ?_⟩
  have he : beltS m γ x z ^ γ = balancedA x z ^ γ + balancedC m x z ^ γ :=
    rpow_inv_rpow hp hu.ne'
  rw [trialTilt, piecewise_eq_of_mem _ _ _ hz, ← he]
  exact geom_mean_le_arith_mean2_weighted hu.le (sub_nonneg.mpr hg)
    (rpow_nonneg hp _) (hs z) (by ring)

/-- Integrate the weighted arithmetic-geometric mean inequality against
the power optimizer on the belt, retaining its excess above the pool. -/
theorem beltMass_le [IsFiniteMeasure ν] (m : ℕ) (hx : 0 ≤ x) (hγ : 1 / 2 ≤ γ)
    (hg : γ ≤ 1) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) (δ : ℝ) :
    beltMass ν m γ x δ s ≤ γ * trialIncrease ν m γ x δ +
      γ * (∫ z in beltG δ, balancedPool m x z ∂ν) +
      (1 - γ) * ∫ z in beltG δ, s z ∂ν := by
  have hu := (trialTilt_int (ν := ν) m hx hγ hg δ).const_mul γ
  have hv := hi.const_mul (1 - γ)
  have hp := ae_restrict_mem (μ := ν) (measurable_beltG δ)
  refine (integral_mono_of_nonneg (hp.mono fun z hz => (belt_powers m hx hγ hg hs hz).1)
    (hu.add hv).integrableOn (hp.mono fun z hz => (belt_powers m hx hγ hg hs hz).2)).trans_eq ?_
  rw [integral_add' hu.integrableOn hv.integrableOn, integral_const_mul,
    integral_const_mul, trialTilt_belt m hx hγ hg δ, beltPool]
  ring

end Thermal.Stability.Rate.Leading
