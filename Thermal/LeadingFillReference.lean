/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillInside
public import Thermal.LeadingSinglePotential

@[expose] public section

/-!
# Recovering the single-pole reference law, including its normalization
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {a : ℂ}

/-- Summed marginal of the reference ensemble. -/
def nominal (n : ℕ) (a : ℂ) (z : Circle) : ℝ := n * poissonP a z

theorem nominal_pos (hn : 0 < n) (ha : ‖a‖ < 1) (z : Circle) :
    0 < nominal n a z := mul_pos (Nat.cast_pos.mpr hn) (poissonP_pos ha z)

theorem nominal_profile (ν : Measure Circle) [ν.IsHaarMeasure] (n : ℕ) (ha : ‖a‖ < 1) :
    Profile ν (nominal n a) :=
  profile_continuous ν (continuous_const.mul (poissonP_continuous ha))
    (fun z => mul_nonneg (Nat.cast_nonneg _) (poissonP_pos ha z).le)

theorem nominal_mass (hν : ν.real univ = 2 * π) (n : ℕ) (ha : ‖a‖ < 1) :
    (∫ z, nominal n a z ∂ν) = n := by
  unfold nominal
  rw [integral_const_mul, poissonP_mass ν hν ha, mul_one]

theorem nominal_pairing (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1) :
    pairing ν (nominal n a) (nominal n a) = -(n : ℝ) ^ 2 * log (1 - ‖a‖ ^ 2) := by
  obtain _ | m := n
  · exact absurd hn (lt_irrefl _)
  have he : nominal (m + 1) a = pool m a a := by
    ext z
    rw [nominal, pool_eq, Nat.cast_add, Nat.cast_one]
    ring
  have hd : ‖1 - a * conj a‖ = 1 - ‖a‖ ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (numerator ha).le]
  rw [he, pool_energy hν m ha ha, hd, Nat.cast_succ]
  ring

omit [ν.IsHaarMeasure] in
private theorem weight_bridge (hn : 0 < n) {R : Circle → ℝ} (hR : ∀ z, 0 ≤ R z)
    (γ : ℝ) (y : Fin n → Circle) :
    weight ν γ R R y = exp (-angleCost n γ - γ * pairing ν R R) *
      gibbsWeight γ chordProduct R (circlePotential ν R) y := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : exp (-dysonCost n γ - γ * pairing ν R R) =
      exp (-angleCost n γ - γ * pairing ν R R) / ((n : ℝ) ^ (1 - γ)) ^ n := by
    rw [dysonCost, rpow_def_of_pos hp, ← exp_natCast_mul, ← exp_sub]
    congr 1
    ring
  rw [weight, hd, gibbsWeight]
  simp_rw [Real.div_rpow (hR _) hp.le, ← mul_div_assoc, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem reference_ae (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (γ : ℝ) :
    weight ν γ (nominal n a) (nominal n a) =ᵐ[configBase ν n] ensembleAt n γ ha := by
  have hr : nominal n a =ᵐ[ν] fun z => n * K a z / (2 * π) := by
    exact ae_of_all _ fun z => by rw [nominal, poissonP]; ring
  filter_upwards [one_weight hν hn ha hr γ] with z hz
  rw [weight_bridge hn (fun z => (nominal_pos hn ha z).le), nominal_pairing hν hn ha,
    hz, ← mul_assoc, ← exp_add, show -angleCost n γ - γ * (-(n : ℝ) ^ 2 * log (1 - ‖a‖ ^ 2)) +
      (angleCost n γ + γ * (-(n : ℝ) ^ 2 * log (1 - ‖a‖ ^ 2))) = 0 by ring,
    exp_zero, one_mul]
  rfl

end Thermal.Stability.Rate.Leading.Fill
