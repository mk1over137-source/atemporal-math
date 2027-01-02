/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.DysonMeasure
public import Thermal.PotentialBound
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# Uniform marginal of the normalized circular ensemble
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

noncomputable section

namespace Thermal.Sharp

/-- The uniform one-particle density in angle units. -/
def ρ (n : ℕ) (_ : Circle) : ℝ := (n : ℝ) / (2 * π)

/-- Density of the circular ensemble relative to product angle measure. -/
def P (n : ℕ) (γ : ℝ) (x : Fin n → Circle) : ℝ :=
  exp (-angleCost n γ) / ((2 * π) ^ (1 - γ)) ^ n * chordProduct x ^ (2 * γ)

variable {γ : ℝ} {n : ℕ}

theorem P_nonneg (n : ℕ) (γ : ℝ) (x : Fin n → Circle) : 0 ≤ P n γ x :=
  mul_nonneg (by positivity) (rpow_nonneg (chordProduct_nonneg x) _)

theorem P_continuous (n : ℕ) (hγ : 0 ≤ γ) : Continuous (P n γ) :=
  continuous_const.mul (Weighted.continuous_weight hγ)

theorem P_entropy (ν : Measure Circle) [IsFiniteMeasure ν] (n : ℕ) (hγ : 0 ≤ γ) :
    Integrable (fun x => P n γ x * log (P n γ x)) (Measure.pi fun _ => ν) :=
  (continuous_mul_log.comp (P_continuous n hγ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem potential (ν : Measure Circle) [ν.IsHaarMeasure] (n : ℕ) (x : Circle) :
    circlePotential ν (ρ n) x = 0 := by
  have he (k : ℕ) : (∫ z, (z : ℂ) ^ (k + 1) ∂ν) = 0 := by
    simpa using Dyson.mixed_moment ν 0 (k + 1)
  have hz : circleModes ν (ρ n) = fun _ => 0 := by
    funext k
    simp only [circleModes, ρ, integral_const_mul, he]
    simp
  have hi : Integrable (ρ n) ν := integrable_const ((n : ℝ) / (2 * π))
  have he' : Integrable (fun y => ρ n y * log (ρ n y)) ν := by
    unfold ρ
    exact integrable_const _
  have h := Poisson.V_tendsto hi (fun y => by unfold ρ; positivity) he' x
  refine tendsto_nhds_unique h ?_
  simp [hz, Poisson.V, abelMode]

variable (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)

include hν in
theorem P_mass (n : ℕ) (hγ : 0 ≤ γ) :
    ∫ x, P n γ x ∂Measure.pi (fun _ => ν) = 1 := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let _ : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (P n γ x))) :=
    Dyson.ensemble_probability ν hν n hγ
  have h := measure_univ (μ := μ.withDensity (fun x => ENNReal.ofReal (P n γ x)))
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (P_nonneg n γ))
    (P_continuous n hγ).aestronglyMeasurable, ENNReal.toReal_eq_one_iff]
  exact h

private theorem projection_invariant (hγ : 0 ≤ γ) (i : Fin n) :
    ((ensemble ν (chordProduct (n := n)) γ (angleCost n γ)).map
      (fun x => x i)).IsMulLeftInvariant := by
  constructor
  intro u
  have hm : Measurable (fun x : Circle => u * x) := measurable_const.mul measurable_id
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfu : Measurable (fun y : Circle => f (u * y)) := hf.comp hm
  have h1 : Measurable (fun y : Fin n → Circle => f (u * y i)) :=
    hfu.comp (measurable_pi_apply i)
  have h2 : Measurable (fun y : Fin n → Circle => f (y i)) := hf.comp (measurable_pi_apply i)
  rw [lintegral_map hf hm, lintegral_map hfu (measurable_pi_apply i),
    lintegral_map hf (measurable_pi_apply i)]
  let μ := Measure.pi (fun _ : Fin n => ν)
  let w := fun x => ENNReal.ofReal (P n γ x)
  have hw : Measurable w := (P_continuous n hγ).measurable.ennreal_ofReal
  change (∫⁻ x, f (u * x i) ∂μ.withDensity w) = ∫⁻ x, f (x i) ∂μ.withDensity w
  rw [lintegral_withDensity_eq_lintegral_mul μ hw h1,
    lintegral_withDensity_eq_lintegral_mul μ hw h2]
  conv_rhs => rw [← lintegral_mul_left_eq_self _ (fun _ => u)]
  simp only [Pi.mul_apply, w, P, Weighted.chordProduct_rotate]

include hν

theorem projection (hγ : 0 ≤ γ) (i : Fin n) :
    ((ensemble ν (chordProduct (n := n)) γ (angleCost n γ)).map (fun x => x i)) =
      (ν univ)⁻¹ • ν := by
  let _ := Dyson.ensemble_probability ν hν n hγ
  let _ := projection_invariant ν hγ i
  rw [measure_eq_div_smul
    ((ensemble ν (chordProduct (n := n)) γ (angleCost n γ)).map (fun x => x i)) ν
    (isOpen_univ.measure_pos ν univ_nonempty).ne'
    (measure_ne_top ν univ), Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ,
    preimage_univ, measure_univ, one_div]

theorem marginal (n : ℕ) (hγ : 0 ≤ γ) :
    HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν (P n γ) (ρ n) := by
  change ∑ i : Fin n, (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)).map
      (fun x => x i) = ν.withDensity (fun _ => ENNReal.ofReal ((n : ℝ) / (2 * π)))
  simp only [projection ν hν hγ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    withDensity_const, ENNReal.ofReal_div_of_pos two_pi_pos, ENNReal.ofReal_natCast]
  rw [← hν, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν univ)]
  ext s _
  simp [nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

end Thermal.Sharp
