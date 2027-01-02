/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBalanced

@[expose] public section

/-!
# A test intensity before normalization
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {σ s : Circle → ℝ} {n : ℕ} {γ : ℝ}

/-- A measurable test between the nominal profile and a finite multiple of it.
The multiplier can vary with width. -/
def tiltBounds (σ s : Circle → ℝ) : Prop :=
  Measurable s ∧ (∀ z, σ z ≤ s z) ∧ ∃ B : ℝ, 0 < B ∧ ∀ z, s z ≤ B * σ z

theorem tiltBounds.self (σ : Circle → ℝ) (h : Measurable σ) : tiltBounds σ σ :=
  ⟨h, fun _ => le_rfl, 1, one_pos, fun z => (one_mul (σ z)).symm.le⟩

theorem tiltBounds.integrable (h : tiltBounds σ s) (d : Profile ν σ) :
    Integrable s ν := by
  obtain ⟨hm, hl, B, -, hu⟩ := h
  refine (d.mass.const_mul B).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg ((d.nn z).trans (hl z))]
  exact hu z

private theorem tiltBounds.log_test {ρ : Circle → ℝ} (h : tiltBounds σ s)
    (hs : Continuous σ) (hp : ∀ z, 0 < σ z) (d : Profile ν ρ) {q : ℝ} (hq : 0 < q) :
    LogReference ν ρ (fun z => q * s z) := by
  obtain ⟨hm, hl, B, hB, hu⟩ := h
  have hs' (z) := (hp z).trans_le (hl z)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hs.log fun z => (hp z).ne').continuousOn
  apply LogReference.of_bound d (measurable_const.mul hm) (fun z => mul_pos hq (hs' z))
    (C := |log q| + (|log B| + C))
  intro z
  have h₀ : |log (σ z)| ≤ C := (Real.norm_eq_abs _).symm.trans_le (hC z (mem_univ z))
  have h₁ := log_le_log (hp z) (hl z)
  have h₂ := log_le_log (hs' z) (hu z)
  rw [log_mul hB.ne' (hp z).ne'] at h₂
  rw [Pi.mul_apply, log_mul hq.ne' (hs' z).ne']
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_le]
  exact ⟨by linarith only [h₁, (abs_le.mp h₀).1, abs_nonneg (log B)],
    by linarith only [h₂, (abs_le.mp h₀).2, le_abs_self (log B)]⟩

/-- Monotonicity concerns only the intensity after the semicolon. -/
theorem weight_mono (ν : Measure Circle) (σ : Circle → ℝ) {f g : Circle → ℝ}
    (hg : γ ≤ 1) (hf : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ g z) (y : Fin n → Circle) :
    weight ν γ σ f y ≤ weight ν γ σ g y := by
  unfold weight
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (exp_pos _).le (rpow_nonneg (chordProduct_nonneg y) _))
  exact Finset.prod_le_prod₀ (fun i _ =>
    mul_nonneg (exp_pos _).le (rpow_nonneg (hf _) _)) fun i _ =>
      mul_le_mul_of_nonneg_left (rpow_le_rpow (hf _) (hle _) (sub_nonneg.mpr hg)) (exp_pos _).le

theorem weight_scale (ν : Measure Circle) (σ : Circle → ℝ) (γ : ℝ)
    (hs : ∀ z, 0 ≤ s z) {q : ℝ} (hq : 0 ≤ q) (y : Fin n → Circle) :
    weight ν γ σ (fun z => q * s z) y = (q ^ (1 - γ)) ^ n * weight ν γ σ s y := by
  rw [weight_power, weight_power ν γ σ s y]
  simp_rw [mul_rpow hq (hs _), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

variable [ν.IsHaarMeasure] {W : (Fin n → Circle) → ℝ} {Z u : ℝ}

/-- The normalized subdensity has all the finite-branch data of the labelled problem.
Only the reference profile needs continuity. -/
theorem tiltBounds.law_data (h : tiltBounds σ s) (hν : ν.real univ = 2 * π)
    (hn : 0 < n) (hγ : 0 < γ) (hg : γ ≤ 1)
    (hc : Continuous σ) (hp : ∀ z, 0 ≤ σ z)
    (hm : Measurable W) (hw : ∀ y, 0 ≤ W y) (hZ : 0 < Z)
    (hz : (∫ y, W y ∂configBase ν n) = Z)
    (hb : ∀ᵐ y ∂configBase ν n, W y ≤ exp u * weight ν γ σ s y) :
    ∃ ρ : Circle → ℝ, CircleData ν (fun y => Z⁻¹ * W y) ρ := by
  obtain ⟨-, hl, B, hB, hu⟩ := h
  obtain ⟨D, hD, hd⟩ := weight_ensemble n ν hγ.le hg hc hp
  have h₁ : (∫ y, Z⁻¹ * W y ∂configBase ν n) = 1 := by
    rw [integral_const_mul, hz, inv_mul_cancel₀ hZ.ne']
  let R := Z⁻¹ * (exp u * ((B ^ (1 - γ)) ^ n * D))
  have hR : 0 < R := by unfold R; positivity
  have h₂ : ∀ᵐ y ∂configBase ν n, Z⁻¹ * W y ≤ R * Sharp.P n γ y := by
    filter_upwards [hb] with y hy
    unfold R
    rw [mul_assoc, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left (hy.trans _) (inv_pos.mpr hZ).le
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have ht := weight_mono ν σ hg (fun z => (hp z).trans (hl z)) hu y
    rw [weight_scale ν σ γ hp hB.le] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (hd y) (by positivity))
  obtain ⟨ρ, d, -⟩ := trial_data hν hn hγ hR (measurable_const.mul hm)
    (fun y => mul_nonneg (inv_pos.mpr hZ).le (hw y)) h₁ h₂
  exact ⟨ρ, d⟩

omit [ν.IsHaarMeasure] in
private theorem normalizing_charge (hn : 0 < n) (hg : γ ≤ 1) {S : ℝ} (hS : 0 < S) :
    -((1 - γ) * (S - n)) ≤ log ((((n : ℝ) / S) ^ (1 - γ)) ^ n) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht := log_le_sub_one_of_pos (div_pos hS hp)
  rw [log_div hS.ne' hp.ne'] at ht
  have hh := mul_le_mul_of_nonneg_left ht hp.le
  rw [mul_sub _ (S / n), mul_div_cancel₀ _ hp.ne'] at hh
  rw [log_pow, log_rpow (div_pos hp hS), log_div hp.ne' hS.ne']
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hg)]

/-- Normalizing the auxiliary intensity loses at most its excess mass times
the marginal coefficient. The probability law is always normalized exactly. -/
theorem tiltBounds.gain (h : tiltBounds σ s) (hn : 0 < n) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hc : Continuous σ) (hp : ∀ z, 0 < σ z) (hσ : (∫ z, σ z ∂ν) = n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ} (d : CircleData ν P ρ)
    (hZ : 0 < Z) (hb : ∀ᵐ y ∂configBase ν n, Z * P y ≤ exp u * weight ν γ σ s y) :
    log Z - (1 - γ) * ((∫ z, s z ∂ν) - n) ≤ u - deficit ν γ P ρ := by
  let S := ∫ z, s z ∂ν
  have ds := profile_continuous ν hc fun z => (hp z).le
  have hi := h.integrable ds
  have hS : 0 < S := (Nat.cast_pos.mpr hn).trans_le
    (hσ.symm.trans_le (integral_mono ds.mass hi h.2.1))
  let q : ℝ := n / S
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr hn) hS
  let c := (q ^ (1 - γ)) ^ n
  have hC : 0 < c := by unfold c; positivity
  have hr := h.log_test hc hp (profile_of_law hn d) hq
  have hm : (∫ z, ρ z ∂ν) = ∫ z, q * s z ∂ν := by
    rw [d.mass_eq, integral_const_mul, show q = n / S by rfl]
    exact (div_mul_cancel₀ _ hS.ne').symm
  have ht : ∀ᵐ y ∂configBase ν n, (c * Z / exp u) * P y ≤
      weight ν γ σ (fun z => q * s z) y := by
    filter_upwards [hb] with y hy
    rw [weight_scale ν σ γ (fun z => (hp z).le.trans (h.2.1 z)) hq.le,
      div_mul_eq_mul_div, div_le_iff₀ (exp_pos u)]
    exact (show c * Z * P y = c * (Z * P y) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hy hC.le).trans_eq (by unfold c; ring))
  have hh := subdensity_test hn hγ hg d ds hr (hi.const_mul q) hm
    (div_pos (mul_pos hC hZ) (exp_pos u)) ht
  rw [log_div (mul_pos hC hZ).ne' (exp_pos u).ne', log_mul hC.ne' hZ.ne', log_exp] at hh
  have hl : -((1 - γ) * (S - n)) ≤ log c := normalizing_charge hn hg hS
  change log Z - (1 - γ) * (S - n) ≤ _
  linarith only [hl, hh]

end Thermal.Stability.Rate.Leading
