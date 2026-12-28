/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.EqualDiskLaw

/-!
# The prescribed marginal is attained by a common-pole law
-/

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

variable {n : ℕ} {a : ℂ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ}

private theorem marginal_push (n : ℕ) (ha : ‖a‖ < 1) :
    (ν.withDensity fun z => ENNReal.ofReal (Sharp.ρ n z)).map
        (shift (a := -a) (by rwa [norm_neg])) =
      ν.withDensity (fun z => ENNReal.ofReal ((n : ℝ) * K a z / (2 * π))) := by
  have h : Cayley.Jacobian ν ν (shift ha) (K a) :=
    ⟨(shift_continuous ha).measurable, (K_continuous ha).measurable, K_pos ha, map_kernel ν ha⟩
  have hp : Measurable (fun z => (n : ℝ) * K a z / (2 * π)) :=
    ((continuous_const.mul (K_continuous ha)).div_const _).measurable
  have hq : Measurable (Sharp.ρ n) := measurable_const
  have hm := h.density_map hp hq (fun z => by unfold Sharp.ρ; ring)
  rw [← hm, Measure.map_map (shift_continuous _).measurable (shift_continuous ha).measurable,
    (shift_left ha).id, Measure.map_id]

/-- The normalized common-pole Gibbs law has unit mass with respect to product angle. -/
theorem one_mass (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (he : ρ =ᵐ[ν] fun z => (n : ℝ) * K a z / (2 * π)) (hγ : 0 ≤ γ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
    (∫ x, W x / (∫ y, W y ∂μ) ∂μ) = 1 := by
  dsimp only
  rw [integral_congr_ae (one_normalized hν hn ha he hγ),
    ← (configuration ν ha).integral (Sharp.P_continuous n hγ).measurable,
    Sharp.P_mass ν hν n hγ]

/-- Transporting the circular ensemble also transports its summed marginal. -/
theorem one_marginal (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (he : ρ =ᵐ[ν] fun z => (n : ℝ) * K a z / (2 * π)) (hγ : 0 ≤ γ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
    HasSummedMarginal μ ν (fun x => W x / ∫ y, W y ∂μ) ρ := by
  let D := ensemble ν (chordProduct (n := n)) γ (angleCost n γ)
  have hm : ∑ i, D.map (fun x => x i) = ν.withDensity fun z => ENNReal.ofReal (Sharp.ρ n z) :=
    Sharp.marginal ν hν n hγ
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  have hi (i : Fin n) : (D.map (shifts hb)).map (fun x => x i) =
      (D.map (fun x => x i)).map (shift hb) := by
    rw [Measure.map_map (measurable_pi_apply i) (shifts_continuous hb).measurable,
      Measure.map_map (shift_continuous hb).measurable (measurable_pi_apply i)]
    rfl
  dsimp only [HasSummedMarginal]
  simp_rw [one_pushforward hν hn ha he hγ]
  refine (Finset.sum_congr rfl (fun i _ => hi i)).trans ?_
  rw [← Measure.map_finset_sum (shift_continuous hb).measurable.aemeasurable, hm,
    marginal_push n ha, withDensity_congr_ae (he.mono fun _ hh => congrArg ENNReal.ofReal hh)]

end Thermal.Mobius
