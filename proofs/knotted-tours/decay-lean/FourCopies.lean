/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import FourBase
import Mathlib.Algebra.BigOperators.Fin

/-! # Rearranging four pairs of bit arrays into independent groups -/

namespace FourWalk

/-- Pair corresponding bits first, then transpose the indices of the four
slots and the groups. The order of both copies is preserved. -/
def copies (g m : ℕ) :
    (Fin 4 → ((Fin g → Fin m → Bool) × (Fin g → Fin m → Bool))) ≃ (Fin g → Quad m) :=
  let pair := (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)).symm
  let group := (Equiv.arrowProdEquivProdArrow (Fin g)
    (fun _ => Fin m → Bool) (fun _ => Fin m → Bool)).symm.trans
      (Equiv.piCongrRight fun _ => pair)
  let last := piFinTwoEquiv (fun _ => Sample m)
  let three := (Fin.consEquiv (n := 2) (fun _ => Sample m)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) last)
  let four := (Fin.consEquiv (n := 3) (fun _ => Sample m)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) three)
  (Equiv.piCongrRight (fun _ : Fin 4 => group)).trans
    ((Equiv.piComm (fun _ _ => Sample m)).trans (Equiv.piCongrRight fun _ => four))

/-- Each group contributes the product of the four signed sums. -/
theorem copies_product {g m : ℕ}
    (p : Fin 4 → ((Fin g → Fin m → Bool) × (Fin g → Fin m → Bool))) (i : Fin g) :
    product (copies g m p i) = ∏ j : Fin 4, ∑ k : Fin m, delta ((p j).1 i k, (p j).2 i k) := by
  rw [Fin.prod_univ_four]
  rfl

end FourWalk
