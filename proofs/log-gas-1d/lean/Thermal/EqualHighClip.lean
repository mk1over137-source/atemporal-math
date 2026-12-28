/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.EqualHigh

/-!
# Clipping the exponent in the equality criterion

At particle count one the entire deficit is linear in the exponent. For
larger configurations the variation rules out equality above one.
-/

open MeasureTheory Real Set
noncomputable section

namespace Thermal
open Cayley

private theorem single_entropy (ν : Measure Circle) [IsFiniteMeasure ν]
    {ρ : Circle → ℝ} {P : (Fin 1 → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ => ν) ν P ρ) :
    (∫ x, P x * log (P x) ∂Measure.pi (fun _ => ν)) = ∫ y, ρ y * log (ρ y) ∂ν := by
  let e := MeasurableEquiv.funUnique (Fin 1) Circle
  let μ := Measure.pi fun _ : Fin 1 => ν
  have hd : MeasurePreserving e μ ν := measurePreserving_funUnique ν _
  have hc : Jacobian μ ν e (fun _ => 1) := by
    refine ⟨e.measurable, measurable_const, fun _ => one_pos, ?_⟩
    simp only [ENNReal.ofReal_one]
    change (μ.withDensity 1).map e = ν
    rw [withDensity_one, hd.map_eq]
  have hD := hc.density_map hP (hP.comp e.symm.measurable) fun x => by simp
  have hm' : (μ.withDensity fun x => ENNReal.ofReal (P x)).map e =
      ν.withDensity (fun y => ENNReal.ofReal (ρ y)) := by
    simpa only [HasSummedMarginal, Fin.sum_univ_one] using! hm
  have he := (withDensity_eq_iff_of_sigmaFinite
    (hP.comp e.symm.measurable).ennreal_ofReal.aemeasurable
    hρ.ennreal_ofReal.aemeasurable).mp (hD.symm.trans hm')
  have hq : P ∘ e.symm =ᵐ[ν] ρ := by
    filter_upwards [he] with z hz
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hp _),
      ENNReal.toReal_ofReal (h0 _)] using congrArg ENNReal.toReal hz
  rw [← hd.integral_comp e.measurableEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [hd.quasiMeasurePreserving.ae hq] with x hx
  simp only [Function.comp_apply, e.symm_apply_apply] at hx
  rw [hx]

private theorem single_clip (ν : Measure Circle) [IsFiniteMeasure ν]
    {γ : ℝ} (hγ : 1 < γ) {ρ : Circle → ℝ} {P : (Fin 1 → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ => ν) ν P ρ) :
    let μ := Measure.pi (fun _ : Fin 1 => ν)
    let D := ∫ y, ρ y * circlePotential ν ρ y ∂ν
    let S := ∫ y, ρ y * log (ρ y) ∂ν
    let H := ∫ x, P x * pairSum x ∂μ
    let J := ∫ x, P x * log (P x) ∂μ
    γ * D + (1 - γ) * S - cost 1 γ = 2 * γ * H + J ↔
    1 * D + (1 - 1) * S - dysonCost 1 1 = 2 * 1 * H + J := by
  have he (x : Fin 1 → Circle) : pairSum x = 0 := by
    simp [pairSum]
  dsimp only
  rw [single_entropy ν hρ h0 hP hp hm, dysonCost_one, cost, ite_eq_right hγ.not_ge]
  simp only [he, mul_zero, zero_add, integral_zero, Nat.cast_one, Nat.factorial_one, log_one,
    add_zero, mul_one, one_mul, sub_self, zero_mul]
  constructor
  · intro h
    apply mul_left_cancel₀ (one_pos.trans hγ).ne'
    linarith only [h]
  intro h
  rw [sub_eq_iff_eq_add.mp h]
  ring

/-- For any number of particles reduce equality to the closed Dyson branch. -/
theorem circle_clip_eq_iff (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    {n : ℕ} {γ : ℝ} (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let r := min γ 1
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      cost n γ = 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ ↔
      (γ ≤ 1 ∨ n = 1) ∧
      r * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - r) * (∫ y, ρ y * log (ρ y) ∂ν) -
        dysonCost n r = 2 * r * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  dsimp only
  rcases le_or_gt γ 1 with h | h
  · simp [cost, h]
  rw [min_eq_right h.le]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hN
  · simpa using single_clip ν h hρ h0 hP hp hm
  have hlt := circle_strict ν hν h hN hρ h0 hP hp hm h1 hE hH hS
  exact iff_of_false hlt.ne fun he => he.1.elim h.not_ge hN.ne'

end Thermal
