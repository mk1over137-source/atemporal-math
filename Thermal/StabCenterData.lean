/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskChord
public import Thermal.StabCircleData

@[expose] public section

/-!
# The two transported densities

The inverse disk shift gives pointwise densities with respect to Haar measure
and its product. The marginal identity is an equality of measures, so it
follows directly from the corresponding change of variables on each space.
-/

open MeasureTheory Real

noncomputable section

namespace Thermal.Mobius

variable {a : ℂ} {n : ℕ} {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

/-- Density of the pushforward on the circle by the shift of parameter `a`. -/
def movedDensity (ha : ‖a‖ < 1) (ρ : Circle → ℝ) (z : Circle) : ℝ :=
  let w := shift (a := -a) (by rwa [norm_neg]) z
  ρ w / K a w

/-- Density of the pushforward on configurations by the same shift in each coordinate. -/
def movedJoint (ha : ‖a‖ < 1) (P : (Fin n → Circle) → ℝ) (z : Fin n → Circle) : ℝ :=
  let w := shifts (a := -a) (by rwa [norm_neg]) z
  P w / jac a w

theorem measurable_movedDensity (ha : ‖a‖ < 1) (hρ : Measurable ρ) :
    Measurable (movedDensity ha ρ) := by
  have hm := (shift_continuous (a := -a) (by rwa [norm_neg])).measurable
  exact (hρ.comp hm).div ((K_continuous ha).measurable.comp hm)

theorem measurable_movedJoint (ha : ‖a‖ < 1) (hP : Measurable P) :
    Measurable (movedJoint ha P) := by
  have hm := (shifts_continuous (n := n) (a := -a) (by rwa [norm_neg])).measurable
  exact (hP.comp hm).div ((jac_continuous ha).measurable.comp hm)

theorem pull_density (ha : ‖a‖ < 1) (ρ : Circle → ℝ) (x : Circle) :
    K a x * movedDensity ha ρ (shift ha x) = ρ x := by
  simp only [movedDensity, shift_left ha x, mul_div_cancel₀ _ (K_pos ha x).ne']

theorem pull_joint (ha : ‖a‖ < 1) (P : (Fin n → Circle) → ℝ) (x : Fin n → Circle) :
    jac a x * movedJoint ha P (shifts ha x) = P x := by
  simp only [movedJoint, shifts_left ha x, mul_div_cancel₀ _ (jac_pos ha x).ne']

variable {ν : Measure Circle} [ν.IsHaarMeasure]

theorem point_change (ν : Measure Circle) [ν.IsHaarMeasure] (ha : ‖a‖ < 1) :
    Cayley.Jacobian ν ν (shift ha) (K a) :=
  ⟨(shift_continuous ha).measurable, (K_continuous ha).measurable, K_pos ha, map_kernel ν ha⟩

theorem moved_law (ha : ‖a‖ < 1) (hP : Measurable P) (ν : Measure Circle) [ν.IsHaarMeasure] :
    let μ := Measure.pi (fun _ : Fin n => ν)
    (μ.withDensity fun x => ENNReal.ofReal (P x)).map (shifts ha) =
      μ.withDensity fun x => ENNReal.ofReal (movedJoint ha P x) :=
  (configuration ν ha).density_map hP (measurable_movedJoint ha hP) (pull_joint ha P)

theorem moved_marginal (ha : ‖a‖ < 1) (hP : Measurable P) (hρ : Measurable ρ)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ) :
    HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν (movedJoint ha P) (movedDensity ha ρ) := by
  unfold HasSummedMarginal at hm ⊢
  rw [← moved_law ha hP ν, ← (point_change ν ha).density_map hρ (measurable_movedDensity ha hρ)
    (pull_density ha ρ), ← hm, ← Measure.sum_fintype, ← Measure.sum_fintype,
    Measure.map_sum (shift_continuous ha).measurable.aemeasurable]
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [Measure.map_map (measurable_pi_apply i) (shifts_continuous ha).measurable,
    Measure.map_map (shift_continuous ha).measurable (measurable_pi_apply i)]
  rfl

/-- First moment in the transported frame, computed against the original density. -/
theorem moved_moment (ha : ‖a‖ < 1) (ρ : Circle → ℝ) (ν : Measure Circle) [ν.IsHaarMeasure] :
    (∫ z, movedDensity ha ρ z • (z : ℂ) ∂ν) = ∫ z, ρ z • (shift ha z : ℂ) ∂ν := by
  have he := (shift_continuous ha).isClosedEmbedding (shift_left ha).injective
  conv_lhs => rw [← map_kernel ν ha]
  rw [he.integral_map, integral_withDensity_eq_integral_toReal_smul
    (K_continuous ha).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (K_pos ha _).le, smul_smul, pull_density]

end Thermal.Mobius
