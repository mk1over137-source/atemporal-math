/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PotentialBoundary

@[expose] public section

/-!
# Thermal inequalities from the explicit rate estimate

All analytic data are constructed for the given density. The only auxiliary
hypothesis here is the algebraic sign estimate at a single positive time,
quantified over the admissible Fourier data.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal.Poisson

/-- The positive-time rate sign, before choosing the Fourier data. -/
def Sign (ν : Measure Circle) (n : ℕ) (γ : ℝ) : Prop :=
  ∀ t : ℕ → ℂ, (Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2) →
    ∀ s, 0 < s → (∀ z, 0 < p n t s z) →
      0 ≤ logPartitionRate (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)) γ
        (V t) (V' t) (p n t) (p' n t) s + 2 * γ * ∑' k, ‖radialMode t s k‖ ^ 2

variable {n : ℕ} {γ : ℝ}

theorem intensity {ν : Measure Circle} {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1) : ∫ x, ρ x ∂ν = n := by
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  unfold HasSummedMarginal at hm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hρ.aestronglyMeasurable]
  have he := congrArg (fun μ : Measure Circle => μ univ) hm
  simp only [sum_apply, Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp), h1, ENNReal.ofReal_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at he
  exact he ▸ ENNReal.toReal_natCast n

/-- The finite circle inequality given the sign estimate. -/
theorem circle_of_sign (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hn : 0 < n) (hrate : Sign ν n γ)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  have hm' := intensity hρ h0 hp hm h1
  have hi := Integrable.of_integral_ne_zero (hm'.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have ht := finite hi h0 hS
  obtain ⟨A, hA, -⟩ := V_bounded hi h0 hS
  let a := evolution ν hν hγ hγ' ht (fun _ => p_positive ν h0 hn hm')
  have hV : a.V = V (circleModes ν ρ) := rfl
  have hs : ∀ s, 0 < s → 0 ≤ a.rate s :=
    fun s hs => hrate _ ht s hs (p_positive ν h0 hn hm' hs)
  have hb : Nonempty (Along a) := boundary ν hν hγ hγ' hρ h0 hS hn hm'
  obtain ⟨bd⟩ := hb
  have := Weighted.haar_nullSingleton ν
  refine circle_of_rate_along a hs bd hn (L := -A) ?_ ?_ hP hp hm h1 hE hH hS
  · rw [hV]
    exact fun s _ x => (abs_le.mp (hA s x)).1
  · rw [hV]
    intro s hs x
    rw [V, ite_eq_left hs]

open Cayley

/-- The finite line theorem given the sign at the clipped exponent. -/
theorem line_of_sign (hγ : 0 < γ) (hn : 0 < n) (hrate : Sign angle n (min γ 1))
    {ρ : ℝ → ℝ} {P : (Fin n → ℝ) → ℝ}
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x) (h1 : ∫ x, P x ∂Measure.pi (fun _ => volume) = 1)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ)
    (hmom : Integrable fun x => ρ x * log (1 + |x|))
    (hent : Integrable fun x => ρ x * log⁺ (ρ x))
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ => volume))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ => volume)) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x)) -
      cost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  have h : LineData P ρ := ⟨hn, hP, hp, h1, hρ, h0, hm, hmom, hent, hE, hH⟩
  have hν : angle.real univ = 2 * π := by
    rw [Measure.real, angle_mass, ENNReal.toReal_ofReal two_pi_pos.le]
  obtain ⟨hJ', hH', hS', -⟩ := h.transfer γ
  exact h.all_temperatures (circle_of_sign angle hν (lt_min hγ one_pos).le (min_le_right _ _)
    hn hrate (measurable_density hρ) (density_nonneg h0) (measurable_joint hP)
    (joint_nonneg hp) (marginal hP hρ hm) h.joint_mass hJ' hH' hS')

end Thermal.Poisson
