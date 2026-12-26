/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShufflePair
import ShufflePairSlots
import ShufflePairBits

/-! # The uniform order estimate from the fixed-order fourth differences -/

namespace ShuffleCS
open Equiv Finset Trigap
open scoped BigOperators
noncomputable section
variable {I A D : Type*} {n : ℕ}

open scoped Classical in
/-- Pass from the fourth differences at fixed order to the estimate on
the original uniform experiment. The input concerns only local crossing
products, with no independence or tail hypotheses on those products. -/
theorem experiment_bound [Fintype I] [LinearOrder I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D] [DecidableEq D]
    (e : Fin 3 × I × A ↪ Fin n) (F : Experiment n D → ℝ) (r : ℝ)
    (l : Fin n → Fin n → ℝ) (m : Fin n → D → ℝ) (hl : ∀ i j, l i j = l j i)
    {η M : ℝ} (hη : 0 < η) (hM : 0 < M) (hV : M^2 ≤ Fintype.card (A × A × A))
    (hn : n ≤ 6 * Fintype.card I * Fintype.card A)
    (hf : ∀ ω p s t, four (fun x => F (experiment e ω x)) p s t =
      fourthSum e ω.1 l m p s t) :
    ‖𝔼 y, phase (r * F y)‖ ^ 64 ≤ (exceptional η M (pairTensor l m r)).dens +
      2 * Real.exp (-rate η (η^2/(8*36^2)) * Fintype.card I) := by
  rw [← experiment_expect e (fun y => phase (r * F y))]
  exact shuffle e (fun ω x => F (experiment e ω x)) r (pairTensor l m r) hη hM hV hn
    (fun ω p => mixed_pairs e ω.1 l m hl _ p r (hf ω p))

end
end ShuffleCS
