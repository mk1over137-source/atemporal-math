/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateExamples

@[expose] public section

/-!
# Finite laws from positive continuous reference profiles

Here the trial weight is compared directly with the circular ensemble.
The constants in that comparison are local to one profile.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {ν : Measure Circle} {σ ρ : Circle → ℝ} {γ : ℝ} {n : ℕ}

theorem profile_continuous (ν : Measure Circle) [IsFiniteMeasure ν]
    (hc : Continuous σ) (hs : ∀ z, 0 ≤ σ z) : Profile ν σ :=
  ⟨hc.measurable, hs,
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (continuous_mul_log.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

theorem reference_continuous (hc : Continuous σ) (hs : ∀ z, 0 < σ z)
    (hi : Integrable ρ ν) : LogReference ν ρ σ := by
  have hl := hc.log (fun z => (hs z).ne')
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hl.continuousOn
  exact ⟨hc.measurable, fun z => (hs z).le, fun z _ => hs z,
    hi.mul_bdd hl.aestronglyMeasurable (ae_of_all _ fun z => hB z (Set.mem_univ z))⟩

/-- Adapt the ensemble estimate in Thermal.EqualHighModel to the present
weight. The tilt profile need not be an equality profile. -/
theorem weight_ensemble (n : ℕ) (ν : Measure Circle) [ν.IsHaarMeasure]
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hc : Continuous σ) (hs : ∀ z, 0 ≤ σ z) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : Fin n → Circle, weight ν γ σ σ x ≤ B * Sharp.P n γ x := by
  have d := profile_continuous ν hc hs
  obtain ⟨A, _, ha⟩ := Poisson.V_bounded d.mass d.nn d.ent
  obtain ⟨R, hr⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let D := exp (-angleCost n γ) / ((2 * π) ^ (1 - γ)) ^ n
  let H := exp (-dysonCost n γ - γ * pairing ν σ σ)
  let L := exp (2 * γ * A) * (max R 1) ^ (1 - γ)
  have hD : 0 < D := by unfold D; positivity
  have hH : 0 < H := exp_pos _
  have hL : 0 < L := by unfold L; positivity
  have he (z : Circle) : exp (2 * γ * circlePotential ν σ z) * σ z ^ (1 - γ) ≤ L := by
    have hz := (le_abs_self (σ z)).trans ((hr z (Set.mem_univ z)).trans (le_max_left R 1))
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (ha z)).2
      (by positivity))) (rpow_le_rpow (hs z) hz (sub_nonneg.mpr hg))
      (rpow_nonneg (hs z) _) (exp_pos _).le
  refine ⟨H * L ^ n / D, by positivity, fun x => ?_⟩
  have ht : (∏ i, exp (2 * γ * circlePotential ν σ (x i)) * σ (x i) ^ (1 - γ)) ≤ L ^ n :=
    calc
      _ ≤ ∏ _i : Fin n, L := Finset.prod_le_prod₀ (fun i _ =>
        mul_nonneg (exp_pos _).le (rpow_nonneg (hs _) _)) fun i _ => he (x i)
      _ = L ^ n := by simp
  change H * chordProduct x ^ (2 * γ) * _ ≤ H * L ^ n / D * (D * chordProduct x ^ (2 * γ))
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne', mul_right_comm H]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hH.le)
    (rpow_nonneg (chordProduct_nonneg x) _)

variable [ν.IsHaarMeasure] {W : (Fin n → Circle) → ℝ} {Z : ℝ}

/-- Finiteness of the normalized raw trial follows from a weight bound
almost everywhere. Only positivity is needed for the total normalization. -/
theorem weight_data (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) (hγ : 0 < γ) (hg : γ ≤ 1)
    (hc : Continuous σ) (hs : ∀ z, 0 ≤ σ z) (hm : Measurable W) (hp : ∀ y, 0 ≤ W y)
    (hw : W ≤ᵐ[Measure.pi (fun _ => ν)] weight ν γ σ σ)
    (hz : (∫ y, W y ∂Measure.pi (fun _ => ν)) = Z) (hZ : 0 < Z) :
    ∃ w : Circle → ℝ, CircleData ν (fun y => Z⁻¹ * W y) w := by
  obtain ⟨B, hb, hh⟩ := weight_ensemble n ν hγ.le hg hc hs
  have h₁ : (∫ y, Z⁻¹ * W y ∂Measure.pi (fun _ => ν)) = 1 := by
    rw [integral_const_mul, hz, inv_mul_cancel₀ hZ.ne']
  have h₂ : ∀ᵐ y ∂Measure.pi (fun _ => ν), Z⁻¹ * W y ≤ Z⁻¹ * B * Sharp.P n γ y := by
    filter_upwards [hw] with y hy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hy.trans (hh y)) (by positivity)
  obtain ⟨w, d, _⟩ := trial_data hν hn hγ (mul_pos (inv_pos.mpr hZ) hb) (measurable_const.mul hm)
    (fun y => mul_nonneg (by positivity) (hp y)) h₁ h₂
  exact ⟨w, d⟩

/-- Project two selected submeasures of the raw intensity, with all
normalizations included. -/
theorem scaled_pieces (hm : Measurable W) (hZ : 0 < Z)
    (d : CircleData ν (fun y => Z⁻¹ * W y) ρ) (hn : 0 < n)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {m C : ℝ} (hC : 0 ≤ C)
    {α β : Measure Circle} (h : α + β ≤ intensity ν W)
    (h₁ : α ≤ law ν (fun z => Z * (C * K a z))) (h₂ : β ≤ law ν (fun z => Z * (C * K b z)))
    (h₃ : Z * m ≤ α.real Set.univ) (h₄ : Z * m ≤ β.real Set.univ) : retains ν ρ a b m C := by
  let t := ENNReal.ofReal (Z⁻¹)
  have sm {μ ξ : Measure Circle} (hl : μ ≤ ξ) : t • μ ≤ t • ξ :=
    fun E => mul_le_mul_right (hl E) _
  have dom {c : ℂ} (hc : ‖c‖ < 1) {μ : Measure Circle}
      (hl : μ ≤ law ν (fun z => Z * (C * K c z))) : t • μ ≤ law ν (fun z => C * K c z) := by
    have hh := sm hl
    rw [law_scale ν (f := fun z => C * K c z)
      (measurable_const.mul (K_continuous hc).measurable) hZ.le,
      smul_smul] at hh
    unfold t at hh
    rwa [← ENNReal.ofReal_mul (inv_pos.mpr hZ).le, inv_mul_cancel₀ hZ.ne',
      ENNReal.ofReal_one, one_smul] at hh
  have mass {μ : Measure Circle} (hl : Z * m ≤ μ.real Set.univ) : m ≤ (t • μ).real Set.univ := by
    unfold t
    rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_pos.mpr hZ).le, le_inv_mul_iff₀ hZ]
    exact hl
  refine retains_of_measures (profile_of_law hn d) ha hb hC ?_ (dom ha h₁) (dom hb h₂)
    (mass h₃) (mass h₄)
  have he : intensity ν (fun y => Z⁻¹ * W y) = law ν ρ := d.hm
  rw [← he, scaled_intensity ν hm (inv_pos.mpr hZ).le, ← smul_add]
  exact sm h

/-- To supply the normalized sample it suffices to estimate the integral
and two submeasures of the raw intensity, with a positive continuous tilt. -/
theorem rawTrial_of_pieces (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ ≤ 1) (hc : Continuous σ) (hs : ∀ z, 0 < σ z)
    (hσ : (∫ z, σ z ∂ν) = n) (hm : Measurable W) (hp : ∀ y, 0 ≤ W y)
    (hw : W ≤ᵐ[Measure.pi (fun _ => ν)] weight ν γ σ σ)
    (hz : (∫ y, W y ∂Measure.pi (fun _ => ν)) = Z) (hZ : 0 < Z)
    {a : ℂ} (ha : ‖a‖ < 1) {x m c C : ℝ} (hd : 1 - ‖a‖ ≤ width x)
    (hC : 0 ≤ C) (h₀ : 0 ≤ m) (hm' : m ≤ 1) (ht : 1 - m ≤ C * scale γ x)
    {α β : Measure Circle} (h : α + β ≤ intensity ν W)
    (h₁ : α ≤ law ν (fun z => Z * (C * K a z))) (h₂ : β ≤ law ν (fun z => Z * (C * K (-a) z)))
    (h₃ : Z * m ≤ α.real Set.univ) (h₄ : Z * m ≤ β.real Set.univ)
    (gain : 1 + c * scale γ x - C * loss γ x ≤ exp (threshold n γ) * Z) :
    rawTrial ν n γ c C x := by
  obtain ⟨w, d⟩ := weight_data hν hn hγ hg hc (fun z => (hs z).le) hm hp hw hz hZ
  have he := scaled_pieces hm hZ d hn ha (show ‖-a‖ < 1 by rwa [norm_neg]) hC h h₁ h₂ h₃ h₄
  have hmass := (Poisson.intensity d.hρ d.h0 d.hp d.hm d.h1).trans hσ.symm
  refine rawTrial_of_weight hn hγ.le hg d ha hd h₀ hm' ht he
    (profile_continuous ν hc (fun z => (hs z).le)) (reference_continuous hc hs
      (d.density_integrable hn)) hmass hZ ?_ gain
  filter_upwards [hw] with y hy
  rwa [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]

end Thermal.Stability.Rate
