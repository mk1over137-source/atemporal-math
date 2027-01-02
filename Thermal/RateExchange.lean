/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDominated

@[expose] public section

/-!
# Exactly two coordinates have to be exchanged

The integral of the geometric mean factors. Equal coordinates
contribute one, and each of the two distinguished positions supplies
a single affinity.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {a b : ℂ} {i k : Fin n} {ν : Measure Circle}

theorem affinity_symm (ν : Measure Circle) (a b : ℂ) : affinity ν a b = affinity ν b a := by
  unfold affinity
  simp_rw [mul_comm (poissonP a _)]

theorem root_prod (i k : Fin n) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (x : Fin n → Circle) :
    √(independent i a b x * independent k a b x) =
      ∏ j, √(poissonP (labelled i a b j) (x j) * poissonP (labelled k a b j) (x j)) := by
  rw [independent, independent, ← Finset.prod_mul_distrib]
  exact Real.sqrt_prod _ fun j _ =>
    mul_nonneg (poissonP_pos (labelled_inside ha hb i j) _).le
      (poissonP_pos (labelled_inside ha hb k j) _).le

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
include hν

theorem affinity_self (ha : ‖a‖ < 1) : affinity ν a a = 1 := by
  unfold affinity
  have h (z : Circle) : √(poissonP a z * poissonP a z) = poissonP a z := by
    rw [← sq, sqrt_sq (poissonP_pos ha z).le]
  simp_rw [h]
  exact poissonP_mass ν hν ha

theorem label_factor (a : ℂ) (hb : ‖b‖ < 1) (hne : i ≠ k) (j : Fin n) :
    affinity ν (labelled i a b j) (labelled k a b j) =
      (if j = i then affinity ν a b else 1) * (if j = k then affinity ν a b else 1) := by
  by_cases hi : j = i
  · subst j
    simp [labelled, hne]
  by_cases hk : j = k
  · subst j
    simp [labelled, hi, affinity_symm ν b a]
  simp [labelled, hi, hk, affinity_self hν hb]

theorem independent_overlap (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hne : i ≠ k) :
    (∫ x, √(independent i a b x * independent k a b x) ∂Measure.pi (fun _ => ν)) =
      affinity ν a b ^ 2 := by
  simp_rw [root_prod i k ha hb]
  rw [integral_fintype_prod_eq_prod (fun (j : Fin n) (z : Circle) =>
    √(poissonP (labelled i a b j) z * poissonP (labelled k a b j) z))]
  change (∏ j, affinity ν (labelled i a b j) (labelled k a b j)) = _
  simp_rw [label_factor hν a hb hne]
  rw [Finset.prod_mul_distrib, sq]
  simp

end Thermal.Stability.Rate
