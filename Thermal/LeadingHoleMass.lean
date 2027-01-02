/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingHoleTails

@[expose] public section

/-!
# The missing masses at both poles cover the belt
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Hole


variable {ν : Measure Circle} [ν.IsHaarMeasure] {δ x : ℝ} {m : ℕ}

theorem pool_sum (m : ℕ) (x : ℝ) :
    balancedPool m x = balancedA x + balancedC m x :=
  funext (pool_eq m (poleAt x) (-poleAt x))

theorem right_interior (hx : 0 ≤ x) : ‖-poleAt x‖ < 1 := by
  rw [norm_neg]
  exact poleAt_internal hx

theorem right_continuous (m : ℕ) (hx : 0 ≤ x) : Continuous (balancedC m x) :=
  continuous_const.mul (poissonP_continuous (right_interior hx))

theorem right_pos (hm : 0 < m) (hx : 0 ≤ x) (z : Circle) : 0 < balancedC m x z :=
  mul_pos (Nat.cast_pos.mpr hm) (poissonP_pos (right_interior hx) z)

private theorem tail_mass (hν : ν.real univ = 2 * π) {I : Set Circle}
    (hI : MeasurableSet I) {f : Circle → ℝ} (hi : Integrable f ν) (m : ℕ)
    (hδ : 0 < δ) (hu : ∀ z ∈ I, f z ≤ tailCoeff m δ * width x) :
    (∫ z in I, f z ∂ν) ≤ (2 * π * tailCoeff m δ) * width x := by
  have hp : 0 ≤ tailCoeff m δ * width x :=
    mul_nonneg (by unfold tailCoeff; positivity) (exp_pos _).le
  have hc := integrable_const (μ := ν) (tailCoeff m δ * width x)
  refine (setIntegral_mono_on hi.integrableOn hc.integrableOn hI hu).trans
    ((setIntegral_le_integral hc (ae_of_all _ fun _ => hp)).trans_eq ?_)
  rw [integral_const, smul_eq_mul, hν, ← mul_assoc]

theorem tails (hν : ν.real univ = 2 * π) (m : ℕ) (hδ : 0 < δ) (hx : 0 ≤ x)
    (hw : width x ≤ 1 / 2) :
    (∫ z in (northCap δ)ᶜ, balancedA x z ∂ν) ≤ 2 * π * tailCoeff m δ * width x ∧
    (∫ z in (southCap δ)ᶜ, balancedC m x z ∂ν) ≤ 2 * π * tailCoeff m δ * width x :=
  ⟨tail_mass hν measurableSet_ball.compl (poissonP_int (poleAt_internal hx)) m hδ
    (fun _ => upper_left m hδ hw),
   tail_mass hν measurableSet_ball.compl ((poissonP_int (right_interior hx)).const_mul m) m hδ
    (fun _ => upper_right m hδ hw)⟩

theorem belt_le (ν : Measure Circle) [ν.IsHaarMeasure] (hm : 0 < m)
    (hx : 0 ≤ x) (δ : ℝ) :
    (∫ z in beltG δ, balancedPool m x z ∂ν) ≤
      (∫ z in (northCap δ)ᶜ, balancedA x z ∂ν) +
      ∫ z in (southCap δ)ᶜ, balancedC m x z ∂ν := by
  have ha : Integrable (balancedA x) ν := poissonP_int (poleAt_internal hx)
  have hb : Integrable (balancedC m x) ν := (poissonP_int (right_interior hx)).const_mul m
  rw [pool_sum, integral_add' ha.integrableOn hb.integrableOn]
  exact add_le_add
    (setIntegral_mono_set ha.integrableOn (ae_of_all _ fun z => (poissonP_pos
      (poleAt_internal hx) z).le) (ae_of_all _ fun _ hz h => hz (Or.inl h)))
    (setIntegral_mono_set hb.integrableOn (ae_of_all _ fun z => (right_pos hm hx z).le)
      (ae_of_all _ fun _ hz h => hz (Or.inr h)))

end Thermal.Stability.Rate.Leading.Hole
