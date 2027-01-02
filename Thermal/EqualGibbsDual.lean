/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AllTemperatures

@[expose] public section

/-!
# Equality in the circle bound and the normalized Gibbs density

The measure and positive-time evolution are fixed by the given marginal.
No independent positivity assumption on that marginal is needed.
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal

variable {n : ℕ} {γ : ℝ}

open Poisson

/-- The dual mass is positive, and saturation requires the dual and Gibbs identities. -/
theorem circle_dual_data (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
    0 < (∫ x, W x ∂μ) ∧
    (γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n γ = 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ ↔
      log (∫ x, W x ∂μ) = angleCost n γ + γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) ∧
      P =ᵐ[μ] fun x => W x / ∫ y, W y ∂μ) := by
  have hm' := intensity hρ h0 hp hm h1
  have hi := Integrable.of_integral_ne_zero (hm'.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have ht := finite hi h0 hS
  obtain ⟨A, hA, -⟩ := V_bounded hi h0 hS
  let a := evolution ν hν hγ.le hγ' ht (fun _ => p_positive ν h0 hn hm')
  have hs : ∀ s, 0 < s → 0 ≤ a.rate s :=
    fun s hs => poisson_sign ν hγ hγ' hn _ ht s hs (p_positive ν h0 hn hm' hs)
  have hb : Nonempty (Along a) := boundary ν hν hγ.le hγ' hρ h0 hS hn hm'
  obtain ⟨bd⟩ := hb
  have := Weighted.haar_nullSingleton ν
  have hl : ∀ s, 0 < s → ∀ x, -A ≤ a.V s x := fun s _ x => (abs_le.mp (hA s x)).1
  have hx : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes ν ρ) s k * (x : ℂ) ^ (k + 1)).re := by
    intro s hs x
    exact ite_eq_left hs
  have h := circle_with_equality_of_rate_along a hs bd hn hl hx hP hp hm h1 hE hH hS
  exact ⟨h.1, h.2.2⟩

/-- Finite equality exactly characterizes joint saturation of the dual and Gibbs bounds. -/
theorem circle_eq_iff_dual (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n γ = 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ ↔
      log (∫ x, W x ∂μ) = angleCost n γ + γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) ∧
      P =ᵐ[μ] fun x => W x / ∫ y, W y ∂μ := by
  exact (circle_dual_data ν hν hγ hγ' hn hρ h0 hP hp hm h1 hE hH hS).2

/-- At the endpoint, the Gibbs identity has no vanishing density factors.
An equality density therefore has full support in the measure-theoretic sense. -/
theorem circle_pos_of_eq (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν)
    (heq : let μ := Measure.pi (fun _ : Fin n => ν)
    1 * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - 1) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n 1 = 2 * 1 * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), 0 < P x := by
  have hd := circle_dual_data ν hν one_pos le_rfl hn hρ h0 hP hp hm h1 hE hH hS
  have := Weighted.haar_nullSingleton ν
  filter_upwards [(hd.2.mp heq).2, distinct_ae ν] with x hx hinj
  rw [hx]
  refine div_pos ?_ hd.1
  unfold gibbsWeight
  refine mul_pos (Real.rpow_pos_of_pos (chordProduct_pos hinj) _) (Finset.prod_pos fun i _ => ?_)
  rw [sub_self, Real.rpow_zero, mul_one]
  exact exp_pos _

end Thermal
