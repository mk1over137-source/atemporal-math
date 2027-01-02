/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillOverlap

@[expose] public section

/-!
# Finite estimate for the price of a hole

The first-order cost is γ times the excluded mass. The remaining error
is the mass multiplied by an explicit coefficient.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {I : Set Circle}
  {u : Circle → ℝ} {a : ℂ} {γ δ B : ℝ} {P : (Fin n → Circle) → ℝ}

private theorem exp_upper {h : ℝ} (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    exp ((1 - γ) * h) ≤ 1 + (1 - γ) * h + (exp h - 1) * h := by
  let t := (1 - γ) * h
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hg) hh
  have hu : t ≤ h := mul_le_of_le_one_left hh (by linarith)
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add, neg_add_cancel, exp_zero] at he
  have hs := mul_le_mul (sub_le_sub (exp_le_exp.mpr hu) (le_refl 1)) hu ht
    (sub_nonneg.mpr (one_le_exp hh))
  change exp t ≤ 1 + t + _
  linarith only [hs, he]

private theorem price_scalar {h F q : ℝ} (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (he : 1 - F + q * h ≤ exp ((1 - γ) * h)) :
    γ * h ≤ F + (exp h - q) * h := by
  linarith only [he, exp_upper hh hγ hg]

theorem finite_price (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (hγ : 0 < γ) (hg : γ < 1) (hd : 0 ≤ δ) (d : CircleData ν P u)
    (hI : MeasurableSet I) (hs : ∀ᵐ z ∂ν.restrict Iᶜ, u z = 0)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν (nominal n a) z| ≤ δ)
    (hb : ∀ y : Fin n → Circle, ensembleAt n γ ha y ≤ B * prodLaw (poissonP a) y) :
    γ * hole ν n I a ≤ deficit ν γ P u + (exp (hole ν n I a) -
      exp (-4 * n * δ) * surviving n B (overlapMass ν n I a u)) * hole ν n I a := by
  have v := profile_of_law hn d
  have b := nominal_profile ν n ha
  have hm := extend_measurable hI v b
  have hp := extend_nonneg I v b
  have hi := extend_integrable hI v b
  have hl := inside_lower hn hγ hg hI d b hs
  have ho := outside_lower hν hn ha hγ.le hg.le hd v d.mass_eq h hb hI
  have hj := weight_integrable n hγ.le hg.le v hm hp hi
  have hh := hole_nonneg ν n I ha
  have he := extend_mass hI v b
  rw [d.mass_eq] at he
  have hu := integral_exp hν hn hγ hg v hm hp hi hh he
  have hx := add_le_add hl ho
  rw [integral_add_compl (inside_measurable n hI) hj] at hx
  exact price_scalar hh hγ.le hg.le (hx.trans hu)

end Thermal.Stability.Rate.Leading.Fill
