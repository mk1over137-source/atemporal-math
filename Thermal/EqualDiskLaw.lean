/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskTilt
public import Thermal.EqualIdentify

@[expose] public section

/-!
# The common-pole law is the image of the circular ensemble
-/

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

variable {a : ℂ} {n : ℕ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ}

theorem one_potential (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (he : ρ =ᵐ[ν] fun z => (n : ℝ) * K a z / (2 * π)) (z : Circle) :
    circlePotential ν ρ z = -(n : ℝ) * log ‖1 - a * (z : ℂ)‖ := by
  let r := fun z => (n : ℝ) * K a z / (2 * π)
  have hr : Continuous r := (continuous_const.mul (K_continuous ha)).div_const _
  have hi : Integrable r ν := hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (z : Circle) : 0 ≤ r z :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (K_pos ha z).le) two_pi_pos.le
  have hs : Integrable (fun z => r z * log (r z)) ν :=
    (continuous_mul_log.comp hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm (k : ℕ) : circleModes ν r k = (n : ℂ) * a^(k+1) / ((k : ℂ)+1) := by
    have h : r =ᵐ[ν] fun z => (∑ _ : Fin n, K a z) / (2 * π) := by simp [r]
    simpa using profile_modes hν (fun _ : Fin n => ha) h k
  have hpot : circlePotential ν ρ z = circlePotential ν r z :=
    integral_congr_ae (he.mono fun _ h => congrArg (· * _) h)
  rw [hpot]
  apply tendsto_nhds_unique (Poisson.V_tendsto hi hp hs z)
  have ht : Tendsto (fun s : ℝ => 1 - a * (exp (-s) : ℂ) * (z : ℂ)) (𝓝[>] 0)
      (𝓝 (1 - a * (z : ℂ))) := by
    have hh : Continuous (fun s : ℝ => 1 - a * (exp (-s) : ℂ) * (z : ℂ)) := by fun_prop
    simpa [ContinuousWithinAt] using hh.continuousWithinAt (x := 0) (s := Ioi 0)
  refine Tendsto.congr' ?_ (tendsto_const_nhds.mul
    (ht.norm.log (norm_ne_zero_iff.mpr (denominator ha (Circle.norm_coe z).le))))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ((one_fields hn ha hm hs).1 z).symm

omit [ν.IsHaarMeasure] in
private theorem boundary_tilt (ha : ‖a‖ < 1) (hn : 0 < n) (γ : ℝ) {x : Fin n → Circle}
    (he : ∀ i, ρ (x i) = (n : ℝ) * K a (x i) / (2 * π)) :
    exp (-angleCost n γ) * gibbsWeight γ chordProduct ρ (circlePotential ν ρ) x =
      Sharp.P n γ x * tilt γ (fun _ => circlePotential ν ρ) (fun _ => K a) 0 x := by
  have h (i : Fin n) : ρ (x i) / n = K a (x i) / (2 * π) := by
    rw [he]
    field_simp
  rw [gibbsWeight, Sharp.P, tilt_eq_prod γ _ (fun z => K_pos ha z)]
  simp_rw [h, Real.div_rpow (K_pos ha _).le two_pi_pos.le, ← mul_div_assoc,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem one_weight (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (he : ρ =ᵐ[ν] fun z => (n : ℝ) * K a z / (2 * π)) (γ : ℝ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let c := -(n : ℝ)^2 * log (1 - ‖a‖^2)
    gibbsWeight γ chordProduct ρ (circlePotential ν ρ) =ᵐ[μ] fun x =>
      exp (angleCost n γ + γ * c) * (jac a x * Sharp.P n γ (shifts ha x)) := by
  let := Weighted.haar_nullSingleton ν
  dsimp only
  have hall : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), ∀ i,
      ρ (x i) = (n : ℝ) * K a (x i) / (2 * π) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ν) i).ae he
  filter_upwards [hall, distinct_ae ν] with x hx hd
  apply mul_left_cancel₀ (exp_pos (-angleCost n γ)).ne'
  rw [boundary_tilt ha hn γ hx, tilted_density ha (one_potential hν hn ha he) (fun _ => rfl) rfl γ hd,
    ← mul_assoc (exp (-angleCost n γ)), ← exp_add, neg_add_cancel_left]

/-- The Gibbs density in the common-pole case is the pullback of the normalized Dyson density. -/
theorem one_normalized (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (he : ρ =ᵐ[ν] fun z => (n : ℝ) * K a z / (2 * π)) (hγ : 0 ≤ γ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
    (fun x => W x / ∫ y, W y ∂μ) =ᵐ[μ] fun x => jac a x * Sharp.P n γ (shifts ha x) := by
  have hw := one_weight hν hn ha he γ
  have hm := integral_congr_ae hw
  rw [integral_const_mul, ← (configuration ν ha).integral (Sharp.P_continuous n hγ).measurable,
    Sharp.P_mass ν hν n hγ, mul_one] at hm
  dsimp only
  filter_upwards [hw] with x hx
  rw [hx, hm, mul_div_cancel_left₀ _ (exp_pos _).ne']

/-- The product-space law with normalized Gibbs density is the image of Dyson's law under
the inverse disk automorphism, including the conjugation in the parameter convention. -/
theorem one_pushforward (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (he : ρ =ᵐ[ν] fun z => (n : ℝ) * K a z / (2 * π)) (hγ : 0 ≤ γ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
    μ.withDensity (fun x => ENNReal.ofReal (W x / ∫ y, W y ∂μ)) =
      (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)).map
        (shifts (a := -a) (by rwa [norm_neg])) := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let p := fun x => jac a x * Sharp.P n γ (shifts ha x)
  have h := one_normalized hν hn ha he hγ
  dsimp only
  rw [withDensity_congr_ae (h.mono fun x hx => congrArg ENNReal.ofReal hx)]
  have hP := Sharp.P_continuous n hγ
  have hp : Measurable p := ((jac_continuous ha).mul (hP.comp (shifts_continuous ha))).measurable
  have hm : (μ.withDensity (fun x => ENNReal.ofReal (p x))).map (shifts ha) =
      ensemble ν (chordProduct (n := n)) γ (angleCost n γ) :=
    (configuration ν ha).density_map hp hP.measurable (fun _ => rfl)
  rw [← hm, Measure.map_map (shifts_continuous _).measurable (shifts_continuous ha).measurable,
    (shifts_left ha).id, Measure.map_id]

end Thermal.Mobius
