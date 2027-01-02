/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapPairCoefficient

@[expose] public section

/-!
# The reference weight after moving the two blocks apart
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


variable {l : ℕ} {a : ℂ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]

private theorem edge_cut (m : ℕ) (a : ℂ) (γ : ℝ) (x y : Circle) (v : Fin l → Circle) :
    (∏ j, edge m a γ x (prepend y v j)) =
      edge m a γ x y * ∏ j, edge m a γ x (v j) := by
  rw [Fin.prod_univ_succ]
  simp only [prepend, Fin.cons_zero, Fin.cons_succ]

theorem pair_pull (hν : ν.real univ = 2 * π) (ha : ‖a‖ < 1) (hγ : 0 < γ)
    {u : Fin 2 → Circle} {w : Fin l → Circle}
    (hi : Function.Injective (stack (shifts (opposite ha) u) (shifts ha w))) :
    jac (-a) u * jac a w *
        reference ν (l + 1) a γ (stack (shifts (opposite ha) u) (shifts ha w)) =
      price a γ * added l γ * (Sharp.P 2 γ u * ∏ i, factor (-a) (l + 1 : ℕ) γ (u i)) *
        (Sharp.P l γ w * ∏ j, regularFactor (l + 1) a γ u (w j)) := by
  have hx (i : Fin 2) : shifts (opposite ha) u i = move (-a) (u i) := by
    rw [move_eq (opposite ha)]
    rfl
  have he := pull_prepend ha hγ (move (-a) (u 1)) w
  rw [reference_factor hν ha hγ hi, stack, prepend_first, prepend_rest, hx, hx, edge_cut,
    ← pair_coefficient ha l hγ u, ← pair_edges ha γ u w]
  calc
    _ = (((l + 1 : ℕ) : ℝ) + 1)⁻¹ *
          (jac (-a) u * first (l + 1) a γ (move (-a) (u 0))) *
          (jac a w * ensembleAt (l + 1) γ (opposite ha)
            (prepend (move (-a) (u 1)) (shifts ha w))) *
          (edge (l + 1) a γ (move (-a) (u 0)) (move (-a) (u 1)) *
          ∏ j, edge (l + 1) a γ (move (-a) (u 0)) (shifts ha w j)) := by ring
    _ = _ := by rw [he]; ring

end Thermal.Stability.Rate.Leading.Cap
