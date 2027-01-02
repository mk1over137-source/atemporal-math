/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Abel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-!
# Conditional free energy theorem

This earlier reduction takes the model, boundary and Fourier inputs as hypotheses.
The unconditional proof uses Thermal.PoissonEvolution, Thermal.PotentialBoundary
and Thermal.AllTemperatures. See Thermal.FullLine and Thermal.FullCircle for the bounds.
-/

open MeasureTheory Filter Topology Real
open scoped ComplexConjugate

noncomputable section

namespace Thermal

/-- A common witness for real numerals in the statement and the proof modules. -/
theorem two_at_least_two : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩

section

attribute [local instance high] Thermal.two_at_least_two

/-- Angle-measure correction and Dyson integral in the branch γ ≤ 1. -/
def angleCost (n : ℕ) (γ : ℝ) :=
  γ * n * log (2 * π) + log (Gamma (1 + γ * n) / Gamma (1 + γ) ^ n)

end

/-- Cost in (1) of the addendum in the branch 0 < γ ≤ 1. -/
def dysonCost (n : ℕ) (γ : ℝ) :=
  angleCost n γ + (1 - γ) * n * log n

/-- The two branches agree exactly at inverse temperature two. -/
theorem dysonCost_one (n : ℕ) : dysonCost n 1 = n * log (2 * π) + log (n.factorial) := by
  have h : Gamma (1 + 1) = 1 := by simpa using Gamma_nat_eq_factorial 1
  simp [dysonCost, angleCost, h, add_comm (1 : ℝ) (n : ℝ), Gamma_nat_eq_factorial]

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace X] [MeasurableSpace X]
  {n : ℕ} {γ : ℝ} {ω ν : Measure X} [IsFiniteMeasure ν] {t : ℕ → ℂ}
  {P Δ : (Fin n → X) → ℝ} {ρ U : X → ℝ}

/-- The analytic inputs imply (8), given identification of the initial Fourier cost. -/
theorem Evolution.dual (a : Evolution n γ X t) (model : a.Model E F ω)
    (bd : BoundaryInputs ν a.ref γ Δ ρ U a.V a.p (angleCost n γ)) (hγ : 0 < γ)
    (hΔ : ∀ x, 0 ≤ Δ x)
    (hmass : (∫ x, gibbsWeight γ Δ ρ U x ∂Measure.pi (fun _ : Fin n => ν)) ≠ 0)
    (hD : (∫ y, ρ y * U y ∂ν) = ∑' k : ℕ, ((k : ℝ) + 1) * ‖t k‖ ^ 2) :
    log (∫ x, gibbsWeight γ Δ ρ U x ∂Measure.pi (fun _ : Fin n => ν)) ≤
      angleCost n γ + γ * ∫ y, ρ y * U y ∂ν := by
  have hp (s : ℝ) (hs : 0 < s) : ∀ x, 0 < a.p s x := by
    obtain ⟨_, _, h, _, _, hpos, _⟩ := (a.regular s hs).localData
    exact hpos s (mem_of_mem_nhds h)
  rw [hD, add_comm]
  exact sub_le_iff_le_add.mp (a.bound model hγ bd.upper (log_boundary bd hΔ hp hmass))

/-- Reduction for finite angle measure. No symmetry of P or dual bound is assumed. -/
theorem freeEnergy_of_evolution (a : Evolution n γ X t) (model : a.Model E F ω)
    (bd : BoundaryInputs ν a.ref γ Δ ρ U a.V a.p (angleCost n γ)) (hγ : 0 < γ)
    {z : X → ℂ} {L : ℝ} (hz : Measurable z) (hu : ∀ x, ‖z x‖ = 1)
    (hl : ∀ s, 0 < s → ∀ x, L ≤ a.V s x)
    (hex : ∀ s, 0 < s → ∀ x, a.V s x = ∑' k : ℕ, (abelMode t s k * z x ^ (k + 1)).re)
    (hq : ∀ k : ℕ, ((k : ℝ) + 1) • conj (t k) =
      ∫ x, (ρ x : ℂ) * z x ^ (k + 1) ∂ν)
    (hn : 0 < n) (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (hΔ : ∀ x, 0 ≤ Δ x)
    (hd : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), 0 < P x → 0 < Δ x)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * (-log (Δ x))) (Measure.pi fun _ : Fin n => ν))
    (hU : Integrable (fun y => ρ y * U y) ν)
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let lhs := 2 * γ * (∫ x, P x * (-log (Δ x)) ∂μ) + ∫ x, P x * log (P x) ∂μ
    let rhs := γ * (∫ y, ρ y * U y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n γ
    let W := gibbsWeight γ Δ ρ U
    rhs ≤ lhs ∧ (rhs = lhs ↔ log (∫ x, W x ∂μ) =
      angleCost n γ + γ * (∫ y, ρ y * U y ∂ν) ∧
      P =ᵐ[μ] fun x => W x / ∫ y, W y ∂μ) := by
  have hPI := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have hs := (hm.pairing γ hn hP hp bd.density bd.nonneg bd.potential hd hPI h1 hH hU hS).1
  have hw : 0 ≤ᵐ[Measure.pi (fun _ : Fin n => ν)] gibbsWeight γ Δ ρ U := by
    refine ae_of_all _ fun x => mul_nonneg (rpow_nonneg (hΔ x) _) ?_
    refine Finset.prod_nonneg fun i _ => mul_nonneg (exp_pos _).le ?_
    exact rpow_nonneg (div_nonneg (bd.nonneg _) (Nat.cast_nonneg n)) _
  have hmass := mass_pos_of_support bd.integrable (ae_of_all _ hp) hw h1 hs
  have hD := abel_energy bd a.finite hz hu hl hex hq
  exact hm.freeEnergy hn hP hp bd.density bd.nonneg bd.potential hΔ hd hPI h1 hE hH hU hS
    bd.integrable (a.dual model bd hγ hΔ hmass.ne' hD)

end Thermal
