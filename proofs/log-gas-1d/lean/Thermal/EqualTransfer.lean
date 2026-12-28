/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.EqualAll

/-!
# Attainment in both coordinate systems

The normalized Gibbs density of an admissible profile has finite joint
integrals once its mass and summed marginal have been established.
Pulling it back supplies a line model with the same zero deficit.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal
open Cayley

variable {n : ℕ} {γ : ℝ} {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

/-- The line model satisfies all admissibility and finiteness conditions,
and both models attain the extended bounds at inverse temperature `2 * γ`. -/
def AttainsBoth (γ : ℝ) (ρ : Circle → ℝ) (P : (Fin n → Circle) → ℝ) : Prop :=
  let μ := Measure.pi fun _ : Fin n => angle
  let μₙ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
  let σ := lineDensity ρ
  let Q := lineJoint P
  LineData Q σ ∧
  (((γ * (∫ y, ρ y * circlePotential angle ρ y ∂angle) +
      (1 - γ) * (∫ y, ρ y * log (ρ y) ∂angle) - cost n γ : ℝ) : EReal) =
    ((2 * γ : ℝ) : EReal) * Extended.integral μ (fun x => P x * pairSum x) +
      Extended.integral μ (fun x => P x * log (P x))) ∧
  (((γ * (∫ x, ∫ y, σ x * σ y * -log |x - y|) +
      (1 - γ) * (∫ x, σ x * log (σ x)) - cost n γ : ℝ) : EReal) =
    ((2 * γ : ℝ) : EReal) * Extended.integral μₙ (fun x => Q x * pairSum x) +
      Extended.integral μₙ (fun x => Q x * log (Q x)))

private theorem attains_of_finite (hP : Measurable P) (hρ : Measurable ρ)
    (h : LineData (lineJoint P) (lineDensity ρ))
    (hE : Integrable (fun z => P z * log (P z)) (Measure.pi fun _ => angle))
    (hH : Integrable (fun z => P z * pairSum z) (Measure.pi fun _ => angle))
    (he : let μ := Measure.pi (fun _ : Fin n => angle)
      γ * (∫ y, ρ y * circlePotential angle ρ y ∂angle) +
        (1 - γ) * (∫ y, ρ y * log (ρ y) ∂angle) - cost n γ =
        2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ) :
    AttainsBoth γ ρ P := by
  refine ⟨h, ?_, ?_⟩
  · rw [Extended.integral_eq hE, Extended.integral_eq hH, ← EReal.coe_mul, ← EReal.coe_add, he]
  · rw [Extended.integral_eq h.finiteJ, Extended.integral_eq h.finiteH, ← EReal.coe_mul,
      ← EReal.coe_add]
    have ht := inverse_transfer hP hρ h γ
    exact congrArg (fun x : ℝ => (x : EReal)) (by linarith only [he, ht])

/-- A verified marginal and mass suffice for simultaneous attainment. -/
theorem profile_attains (hγ : 0 < γ) (hb : γ ≤ 1 ∨ n = 1) (hn : 0 < n)
    (hρ : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z) (hr : Profiles angle n (min γ 1) ρ)
    (hm : let μ := Measure.pi fun _ : Fin n => angle
          let W := gibbsWeight (min γ 1) (chordProduct (n := n)) ρ (circlePotential angle ρ)
          HasSummedMarginal μ angle (fun x => W x / ∫ y, W y ∂μ) ρ)
    (h1 : let μ := Measure.pi fun _ : Fin n => angle
          let W := gibbsWeight (min γ 1) (chordProduct (n := n)) ρ (circlePotential angle ρ)
          (∫ x, W x / (∫ y, W y ∂μ) ∂μ) = 1) :
    let μ := Measure.pi fun _ : Fin n => angle
    let W := gibbsWeight (min γ 1) (chordProduct (n := n)) ρ (circlePotential angle ρ)
    AttainsBoth γ ρ (fun x => W x / ∫ y, W y ∂μ) := by
  let μ := Measure.pi fun _ : Fin n => angle
  let W := gibbsWeight (min γ 1) (chordProduct (n := n)) ρ (circlePotential angle ρ)
  let P := fun x => W x / ∫ y, W y ∂μ
  have hW : ∀ x, 0 ≤ W x := fun x =>
    mul_nonneg (rpow_nonneg (chordProduct_nonneg x) _) <| Finset.prod_nonneg fun i _ =>
      mul_nonneg (exp_pos _).le (rpow_nonneg (div_nonneg (h0 _) (Nat.cast_nonneg _)) _)
  have hp : ∀ x, 0 ≤ P x := fun x => div_nonneg (hW x) (integral_nonneg hW)
  have hP : Measurable P := by
    have hV := Poisson.measurable_circlePotential angle hρ
    unfold P W gibbsWeight chordProduct
    fun_prop
  have hν : angle.real univ = 2 * π := by
    rw [Measure.real, angle_mass, ENNReal.toReal_ofReal two_pi_pos.le]
  obtain ⟨hE, hH⟩ := circle_model_finite (lt_min hγ one_pos) (min_le_right _ _)
    hn hρ h0 hP hp hm h1 hr Filter.EventuallyEq.rfl
  have hS := hr.integrable_entropy hρ h0
  have h := inverse_data hn hρ h0 hP hp hm h1 hE hH hS
  apply attains_of_finite hP hρ h hE hH
  exact (circle_clip_eq_iff angle hν hn hρ h0 hP hp hm h1 hE hH hS).mpr ⟨hb,
    (circle_shapes angle hν (lt_min hγ one_pos) (min_le_right _ _) hn hρ h0 hP hp hm h1
      hE hH hS).mpr ⟨hr, Filter.EventuallyEq.rfl⟩⟩

end Thermal
