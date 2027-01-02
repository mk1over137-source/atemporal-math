/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapPairPull

@[expose] public section

/-!
# Exact two-label integral at every positive temperature exponent up to one
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


variable {l : ℕ} {a : ℂ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]
  {I : Set Circle}

private theorem split_iff (ha : ‖a‖ < 1) (I : Set Circle)
    (z : (Fin 2 → Circle) × (Fin l → Circle)) :
    Prod.map (shifts (opposite ha)) (shifts ha) z ∈ splitSet l I ↔
      z ∈ onSides l a I := by
  simp only [onSides, Set.mem_prod, allowed, splitSet, Set.mem_ofPred_eq,
    move_eq (opposite ha), move_eq ha]
  rfl

private theorem pair_on_sides (hν : ν.real univ = 2 * π) (ha : ‖a‖ < 1) (hγ : 0 < γ)
    {z : (Fin 2 → Circle) × (Fin l → Circle)}
    (hz : Function.Injective z.1 ∧ Function.Injective z.2) (h : z ∈ onSides l a I) :
    jac (-a) z.1 * jac a z.2 *
      pairTerm ν l a γ I (Prod.map (shifts (opposite ha)) (shifts ha) z) =
      price a γ * added l γ * paired l a I γ z := by
  have hs := (split_iff ha I z).mpr h
  have hsep (i : Fin 2) (j : Fin l) :
      shifts (opposite ha) z.1 i ≠ shifts ha z.2 j := fun e =>
    hs.2 j (show shifts ha z.2 j ∈ I from e ▸ (show shifts (opposite ha) z.1 i ∈ I from hs.1 i))
  have hi := stack_injective
    ((shift_left (opposite ha)).injective.comp hz.1) ((shift_left ha).injective.comp hz.2) hsep
  rw [pairTerm, Set.indicator_of_mem hs, paired, singular, Set.indicator_of_mem h.1,
    regular, Set.indicator_of_mem h, ← mul_assoc]
  exact pair_pull hν ha hγ hi

theorem two_integral (hν : ν.real univ = 2 * π) (l : ℕ) (ha : ‖a‖ < 1)
    (hγ : 0 < γ) (hg : γ ≤ 1) (hI : MeasurableSet I) :
    (∫ z in countSet (l + 2) 2 I, reference ν (l + 1) a γ z ∂configBase ν (l + 2)) =
      ((l + 2).choose 2 : ℝ) * (price a γ * added l γ *
        ∫ y, paired l a I γ y ∂blocksBase ν 2 l) := by
  rw [two_cells ν l ha hγ hg hI, (pair_change ν l ha).integral
    (pairTerm_measurable ν l ha hγ hI)]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [pair_distinct ν l] with z hz
  by_cases h : z ∈ onSides l a I
  · exact pair_on_sides hν ha hγ hz h
  rw [pairTerm, Set.indicator_of_notMem (mt (split_iff ha I z).mp h),
    paired, regular, Set.indicator_of_notMem h, mul_zero, mul_zero, mul_zero]

end Thermal.Stability.Rate.Leading.Cap
