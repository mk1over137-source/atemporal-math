/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapPairLimit

@[expose] public section

/-!
# Inserting the misplaced coordinate into the heavy ensemble
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


open Morris

variable {l : ℕ} {a : ℂ} {γ : ℝ}

theorem pull_prepend (ha : ‖a‖ < 1) (hγ : 0 < γ) (y : Circle) (w : Fin l → Circle) :
    jac a w * ensembleAt (l + 1) γ (opposite ha) (prepend y (shifts ha w)) =
      K (-a) y * insertion l γ * Sharp.P l γ w *
        ∏ j, dist (move (-a) y) (w j) ^ (2 * γ) := by
  rw [ensembleAt, jac_cut, prepend_first, prepend_rest, sharp_cut hγ, others_shifts,
    prepend_rest, shifts_left ha w, move_eq (opposite ha)]
  change _ * (_ * (_ * _ * ∏ j, dist (shift (opposite ha) y) (w j) ^ (2 * γ))) = _
  rw [← mul_assoc, mul_left_comm (jac a w), inverse_jac ha, mul_one]
  ring

theorem sharp_two (hγ : 0 < γ) (u : Fin 2 → Circle) :
    Sharp.P 2 γ u = dist (u 0) (u 1) ^ (2 * γ) / (normalizer 2 γ * (2 * π) ^ 2) := by
  have h : Finset.Ioi (0 : Fin 1) = ∅ := by
    ext j
    rw [Subsingleton.elim j 0]
    simp
  rw [sharp_formula hγ, chord_cut, Fin.prod_univ_one]
  simp only [chordProduct, Fin.prod_univ_one, h, Finset.prod_empty, mul_one]
  rfl

theorem pair_edges (ha : ‖a‖ < 1) (γ : ℝ) (u : Fin 2 → Circle) (w : Fin l → Circle) :
    (∏ j, dist (move (-a) (move (-a) (u 1))) (w j) ^ (2 * γ)) *
      (∏ j, edge (l + 1) a γ (move (-a) (u 0)) (shifts ha w j)) =
        ∏ j, regularFactor (l + 1) a γ u (w j) := by
  have hh := pull_rest_heavy ha (Nat.succ_pos l) γ
  rw [move_eq ha] at hh
  simp only [regularFactor, move_eq ha, Finset.prod_mul_distrib, shifts, Function.comp_apply,
    edge, hh]

end Thermal.Stability.Rate.Leading.Cap
