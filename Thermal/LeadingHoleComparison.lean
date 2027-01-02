/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingHoleGroups

@[expose] public section

/-!
# Quantitative fit of the two retained intensities
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Hole


variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {δ x : ℝ}
  {Q : (Fin (m + 1) → Circle) → ℝ} {u : Circle → ℝ}

/-- Relative entropy in the singleton cap at the nominal reference. -/
def leftFit (ν : Measure Circle) (δ x : ℝ) (u : Circle → ℝ) :=
  relative ν ((northCap δ).indicator u) (balancedA x)

/-- Relative entropy of the other group at the nominal reference. -/
def rightFit (ν : Measure Circle) (m : ℕ) (δ x : ℝ) (u : Circle → ℝ) :=
  relative ν ((northCap δ)ᶜ.indicator u) (balancedC m x)

theorem fit_upper (hν : ν.real univ = 2 * π) (hm : 0 < m) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) (hx : 0 ≤ x) (hw : width x ≤ 1 / 2) (d : CircleData ν Q u) :
    leftFit ν δ x u + rightFit ν m δ x u ≤ 2 * relative ν u (balancedPool m x) +
      ν.real univ * (charge ((2 * π)⁻¹ / 2) (tailCoeff m δ) * width x) := by
  have hu : (∫ z, u z ∂ν) = ∫ z, (balancedA x + balancedC m x) z ∂ν := by
    rw [← pool_sum, d.mass_eq, balancedPool,
      pool_mass hν m (poleAt_internal hx) (right_interior hx), Nat.cast_add, Nat.cast_one]
  rw [pool_sum]
  exact relative_split measurableSet_ball (profile_of_law (Nat.succ_pos m) d)
    (poissonP_continuous (poleAt_internal hx)) (poissonP_pos (poleAt_internal hx))
    (right_continuous m hx) (right_pos hm hx) (exp_pos _) (by positivity)
    (fun _ hz => ⟨lower_left hx _, upper_right m hδ hw (separate hδ' hz)⟩)
    (fun _ hz => ⟨lower_right hm hx _, upper_left m hδ hw hz⟩) hu

theorem fit_lower (hν : ν.real univ = 2 * π) (hm : 0 < m) (hδ : δ < 1 / 2)
    (hx : 0 ≤ x) (d : CircleData ν Q u)
    (hs : ∀ᵐ y ∂configBase ν (m + 1), Q y ≠ 0 → y ∈ ⋃ i, narrowCap δ i) :
    0 ≤ leftFit ν δ x u ∧ 0 ≤ rightFit ν m δ x u := by
  obtain ⟨_, _, df, dg, _⟩ := groups hm hδ (le_refl 0) d hs
  have v := profile_of_law one_pos df
  have w := profile_of_law hm dg
  have ha := poleAt_internal hx
  have hb := right_interior hx
  have hf := reference_continuous (poissonP_continuous ha) (poissonP_pos ha) v.mass
  have hg := reference_continuous (right_continuous m hx) (right_pos hm hx) w.mass
  refine ⟨hf.nonneg v (poissonP_int ha) ?_,
    hg.nonneg w ((poissonP_int hb).const_mul m) ?_⟩
  · rw [df.mass_eq, poissonP_mass ν hν ha, Nat.cast_one]
  unfold balancedC
  rw [dg.mass_eq, integral_const_mul, poissonP_mass ν hν hb, mul_one]

theorem fitted (hm : 0 < m) (hδ : δ < 1 / 2) (d : CircleData ν Q u)
    (hs : ∀ᵐ y ∂configBase ν (m + 1), Q y ≠ 0 → y ∈ ⋃ i, narrowCap δ i) (x : ℝ) :
    pairFit ν m u (poleAt x) (-poleAt x) (leftFit ν δ x u + rightFit ν m δ x u) := by
  obtain ⟨_, _, df, dg, _⟩ := groups hm hδ (le_refl 0) d hs
  refine ⟨_, _, profile_of_law one_pos df, profile_of_law hm dg, ?_, dg.mass_eq,
    ae_of_all _ fun z => ?_, le_rfl⟩
  · rw [df.mass_eq, Nat.cast_one]
  by_cases h : z ∈ northCap δ
  · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (notMem_compl_iff.mpr h), add_zero]
  rw [Set.indicator_of_notMem h, Set.indicator_of_mem (mem_compl h), zero_add]

end Thermal.Stability.Rate.Leading.Hole
