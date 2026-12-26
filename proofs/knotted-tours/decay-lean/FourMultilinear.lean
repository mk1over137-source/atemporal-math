/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourDecay
import Mathlib.Algebra.BigOperators.Fin

/-! # Fourfold differences of separated products and finite sums -/

namespace FourWalk
open ShuffleCS
open scoped BigOperators

variable {g m : ℕ}

/-- In a product with each factor depending on its own input,
the joint difference is the product of the four differences. -/
theorem pure_term (L : Fin 4 → Bits g m → ℝ) (p : Both g m) :
    cube (X := fun _ : Fin 4 => Bits g m) (fun x => ∏ j, L j (x j)) p =
      ∏ j, (L j (p j).1 - L j (p j).2) := by
  simp only [cube, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.tail, Finset.univ_eq_empty, Finset.prod_empty, mul_one, ← sub_mul, ← mul_sub]

/-- Fourfold differences commute with finite summation. -/
theorem cube_sum {ι : Type} [Fintype ι] (f : ι → Input g m → ℝ) (p : Both g m) :
    cube (X := fun _ : Fin 4 => Bits g m) (fun x => ∑ i, f i x) p =
      ∑ i, cube (X := fun _ : Fin 4 => Bits g m) (f i) p := by
  simp only [cube, Finset.sum_sub_distrib]

end FourWalk
