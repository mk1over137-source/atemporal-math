/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.EqualProfiles
import Thermal.EqualDiskMeasure
import Thermal.EqualGibbs
import Thermal.Sharp

/-!
# Integrability of extremal laws

A sum of disk Poisson kernels is bounded. The tilted weight is dominated
by a constant times the circular ensemble, including at collisions.
-/

open MeasureTheory Real Set Filter

noncomputable section

namespace Thermal

variable {n : ℕ} {ν : Measure Circle} {γ : ℝ}
  {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

private theorem upper_profile (hr : Profiles ν n γ ρ) : ∃ M, ∀ᵐ z ∂ν, ρ z ≤ M := by
  obtain ⟨a, ha, -, hρ⟩ := hr
  let f := fun z => (∑ i, Mobius.K (a i) z) / (2 * π)
  have hf : Continuous f := (continuous_finsetSum _ fun i _ =>
    Mobius.K_continuous (ha i)).div_const _
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, hρ.mono fun z hz => ?_⟩
  rw [hz]
  exact (le_abs_self (f z)).trans (hM z (mem_univ z))

private theorem upper_weight [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1)
    (hr : Profiles ν n γ ρ) (h0 : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ ν)
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    ∃ B, ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν),
      gibbsWeight γ chordProduct ρ (circlePotential ν ρ) x ≤ B * Sharp.P n γ x := by
  obtain ⟨M, hM⟩ := upper_profile hr
  obtain ⟨A, -, hA⟩ := Poisson.V_bounded hi h0 hS
  let C := exp (2 * γ * A) * (M / n) ^ (1 - γ)
  let d := exp (-angleCost n γ) / ((2 * π) ^ (1 - γ)) ^ n
  have hd : 0 < d := by unfold d; positivity
  have hbound : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), ∀ i, ρ (x i) ≤ M :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => ν) i).ae hM
  refine ⟨C ^ n / d, hbound.mono fun x hx => ?_⟩
  have hz (i : Fin n) :
      exp (2 * γ * circlePotential ν ρ (x i)) * (ρ (x i) / n) ^ (1 - γ) ≤ C :=
    mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hA _)).2 (by positivity)))
      (rpow_le_rpow (div_nonneg (h0 _) (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right (hx i) (Nat.cast_nonneg _)) (sub_nonneg.mpr hg))
      (rpow_nonneg (div_nonneg (h0 _) (Nat.cast_nonneg _)) _) (exp_pos _).le
  unfold gibbsWeight
  change _ ≤ C ^ n / d * (d * chordProduct x ^ (2 * γ))
  rw [← mul_assoc, div_mul_cancel₀ _ hd.ne', mul_comm (C ^ n)]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (chordProduct_nonneg x) _)
  have hq := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => mul_nonneg (exp_pos _).le
      (rpow_nonneg (div_nonneg (h0 (x i)) (Nat.cast_nonneg n)) _)) (fun i _ => hz i)
  simpa using hq

private theorem entropy_of_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    {M : ℝ} (h : ∀ᵐ x ∂μ, f x ≤ M) : Integrable (fun x => f x * log (f x)) μ := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := 0) (b := M)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  exact (integrable_const K).mono' (hf.mul (measurable_log.comp hf)).aestronglyMeasurable
    (h.mono fun x hx => hK _ ⟨hp x, hx⟩)

theorem Profiles.integrable_entropy [ν.IsHaarMeasure] (hr : Profiles ν n γ ρ)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) :
    Integrable (fun z => ρ z * log (ρ z)) ν := by
  obtain ⟨M, hM⟩ := upper_profile hr
  exact entropy_of_le hρ h0 hM

/-- In the stated equality class the two joint integrals are finite automatically. -/
theorem circle_model_finite [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1) (hn : 0 < n)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hr : Profiles ν n γ ρ)
    (hW : let μ := Measure.pi (fun _ : Fin n => ν)
          let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
          P =ᵐ[μ] fun x => W x / ∫ y, W y ∂μ) :
    Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν) ∧
    Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν) := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
  let Z := ∫ y, W y ∂μ
  have hi := Integrable.of_integral_ne_zero
    ((Poisson.intensity hρ h0 hp hm h1).trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  obtain ⟨B, hB⟩ := upper_weight hγ hg hr h0 hi (hr.integrable_entropy hρ h0)
  have hZ : 0 ≤ Z := integral_nonneg fun x =>
    mul_nonneg (rpow_nonneg (chordProduct_nonneg x) _) <| Finset.prod_nonneg fun i _ =>
      mul_nonneg (exp_pos _).le (rpow_nonneg (div_nonneg (h0 _) (Nat.cast_nonneg _)) _)
  have hbound : ∀ᵐ x ∂μ, P x ≤ B / Z * Sharp.P n γ x := by
    filter_upwards [hB, hW] with x hx hw
    rw [hw, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hx hZ
  let := Weighted.haar_nullSingleton ν
  constructor
  · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((Sharp.P_continuous n hγ.le).const_mul (B / Z)).continuousOn
    exact entropy_of_le hP hp (hbound.mono fun x hx =>
      hx.trans ((le_abs_self _).trans (hM x (mem_univ x))))
  · refine ((Sharp.P_interaction ν n hγ).norm.const_mul (B / Z)).mono'
      (hP.mul (by unfold pairSum; fun_prop)).aestronglyMeasurable ?_
    filter_upwards [hbound] with x hx
    rw [norm_mul, norm_mul, Real.norm_eq_abs (P x), abs_of_nonneg (hp _),
      Real.norm_eq_abs (Sharp.P n γ x), abs_of_nonneg (Sharp.P_nonneg _ _ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end Thermal
