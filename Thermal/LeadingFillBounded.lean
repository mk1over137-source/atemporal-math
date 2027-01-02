/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialWeight

@[expose] public section

/-!
# Auxiliary profiles bounded above and below

The first profile controls the potential and needs only finite entropy.
For the second, a bounded positive approximation permits the normalized
weight itself as a trial law.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} {n : ℕ} {γ B b : ℝ}
  {σ s : Circle → ℝ}

/-- Two-sided bounds are imposed on the tilt only. -/
structure BoundedTilt (s : Circle → ℝ) (b B : ℝ) : Prop where
  meas : Measurable s
  pos : 0 < b
  lo : ∀ z, b ≤ s z
  hi : ∀ z, s z ≤ B

theorem BoundedTilt.positive (d : BoundedTilt s b B) (z : Circle) : 0 < s z :=
  d.pos.trans_le (d.lo z)

theorem BoundedTilt.integrable [IsFiniteMeasure ν] (d : BoundedTilt s b B) : Integrable s ν :=
  (integrable_const B).mono' d.meas.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (d.positive _).le]
    exact d.hi _)

theorem BoundedTilt.log_test {ρ : Circle → ℝ} (d : BoundedTilt s b B) (v : Profile ν ρ) :
    LogReference ν ρ s := by
  apply LogReference.of_bound v d.meas d.positive (C := |log b| + |log B|)
  intro z
  rw [abs_le]
  constructor
  · linarith only [abs_nonneg (log B), neg_abs_le (log b), log_le_log d.pos (d.lo z)]
  linarith only [abs_nonneg (log b), le_abs_self (log B), log_le_log (d.positive z) (d.hi z)]

theorem BoundedTilt.scale (d : BoundedTilt s b B) {q : ℝ} (hq : 0 < q) :
    BoundedTilt (fun z => q * s z) (q * b) (q * B) :=
  ⟨measurable_const.mul d.meas, mul_pos hq d.pos, fun z =>
    mul_le_mul_of_nonneg_left (d.lo z) hq.le, fun z =>
    mul_le_mul_of_nonneg_left (d.hi z) hq.le⟩

variable [ν.IsHaarMeasure]

private theorem bounded_weight (n : ℕ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (a : Profile ν σ) (d : BoundedTilt s b B) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, weight ν γ σ s z ≤ C * Sharp.P n γ z := by
  obtain ⟨A, _, ha⟩ := Poisson.V_bounded a.mass a.nn a.ent
  have hB := (d.positive 1).trans_le (d.hi 1)
  let D := exp (-angleCost n γ) / ((2 * π) ^ (1 - γ)) ^ n
  let H := exp (-dysonCost n γ - γ * pairing ν σ σ)
  let L := exp (2 * γ * A) * B ^ (1 - γ)
  have hD : 0 < D := by unfold D; positivity
  have hH : 0 < H := exp_pos _
  have hL : 0 < L := by unfold L; positivity
  have he (z : Circle) : exp (2 * γ * circlePotential ν σ z) * s z ^ (1 - γ) ≤ L :=
    mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (ha z)) (by positivity)))
      (rpow_le_rpow (d.positive z).le (d.hi z) (sub_nonneg.mpr hg))
      (rpow_nonneg (d.positive z).le _) (exp_pos _).le
  refine ⟨H * L ^ n / D, by positivity, ?_⟩
  intro x
  have ht := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ =>
    mul_nonneg (exp_pos (2 * γ * circlePotential ν σ (x i))).le
      (rpow_nonneg (d.positive (x i)).le (1 - γ))) fun _ _ => he _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at ht
  change H * chordProduct x ^ (2 * γ) * _ ≤ H * L ^ n / D * (D * chordProduct x ^ (2 * γ))
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne', mul_right_comm H]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hH.le)
    (rpow_nonneg (chordProduct_nonneg x) _)

/-- The mass of a weight with second profile of total n is at most one. -/
theorem unit_integral (hν : ν.real univ = 2 * π) (hn : 0 < n) (hγ : 0 < γ) (hg : γ < 1)
    (a : Profile ν σ) (d : BoundedTilt s b B) (hs : (∫ z, s z ∂ν) = n) :
    (∫ z, weight ν γ σ s z ∂configBase ν n) ≤ 1 := by
  by_contra! hc
  let Z := ∫ z, weight ν γ σ s z ∂configBase ν n
  have hZ : 0 < Z := one_pos.trans hc
  obtain ⟨C, hC, he⟩ := bounded_weight n hγ.le hg.le a d
  let P (z : Fin n → Circle) := Z⁻¹ * weight ν γ σ s z
  have hm : Measurable P := measurable_const.mul (weight_measurable n hγ.le a.meas d.meas)
  have hp (z) : 0 ≤ P z := mul_nonneg (inv_pos.mpr hZ).le
    (weight_nonneg ν γ σ (fun z => (d.positive z).le) z)
  have h₁ : (∫ z, P z ∂configBase ν n) = 1 := by
    unfold P
    rw [integral_const_mul, inv_mul_cancel₀ hZ.ne']
  have hu (z) : P z ≤ Z⁻¹ * C * Sharp.P n γ z := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (he z) (inv_pos.mpr hZ).le
  obtain ⟨v, hv, _⟩ := trial_data hν hn hγ (mul_pos (inv_pos.mpr hZ) hC) hm hp h₁
    (ae_of_all _ hu)
  have hr := d.log_test (profile_of_law hn hv)
  have ht (z) : Z * P z ≤ weight ν γ σ s z := by
    unfold P
    rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
  have hf := subdensity_test hn hγ.le hg.le hv a hr d.integrable
    (hv.mass_eq.trans hs.symm) hZ (ae_of_all _ ht)
  exact (neg_neg_of_pos (Real.log_pos hc)).not_ge ((hv.nonneg hν hγ hg hn).trans hf)

end Thermal.Stability.Rate.Leading.Fill
