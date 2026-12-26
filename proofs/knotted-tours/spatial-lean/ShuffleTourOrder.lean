/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleTours
import MinorLists

/-! # Exchange-link coefficients in the two lists of sampled blocks -/
open Equiv EightTrials ExchangeMinor CassonGauss
namespace ShuffleCS
noncomputable section

variable {n : ℕ} (C : Cross (Fin n)) (ω : Perm (Fin n))

/-- Exchange links between two of the first 3N blocks. -/
def links (i j : Fin (3*(n/16))) : ℝ :=
  (swapLink C (ω ∘ uSlot n i) (ω ∘ uSlot n j) : ℤ)

/-- Exchange links from a permuted block to a shared final block. -/
def linksV (i : Fin (3*(n/16))) (j : Fin (n/16)) : ℝ :=
  (swapLink C (ω ∘ uSlot n i) (ω ∘ vSlot n j) : ℤ)

theorem arrows_to_swap (i j : CassonGauss.Block n) :
    CassonGauss.mixed (arrows rfl C ω i j) =
      (swapLink C (ω ∘ place i) (ω ∘ place j) : ℝ) := by
  simp only [arrows,CassonGauss.mixed,← Int.cast_sub]
  apply congrArg (Int.cast (R := ℝ))
  change cycle (path C (ω ∘ place i) true) (ω ∘ place j) -
    cycle (path C (ω ∘ place i) false) (ω ∘ place j) = _
  simp only [swapLink, cycle, Pi.sub_apply, Pi.add_apply, path, Bool.false_eq_true,
    ↓reduceIte]
  abel

theorem active_links (hr : Reciprocal C) :
    across (active (front (n := n) le_rfl) (arrows rfl (transpose C) ω)) = links C ω := by
  funext i j
  unfold across active
  rw [arrows_mixed_transpose, arrows_symm rfl ω hr, arrows_to_swap]
  rfl

theorem active_final :
    finalPair (active (front (n := n) le_rfl) (arrows rfl C ω)) = linksV C ω := by
  funext i j
  have h : place (front (n := n) le_rfl (j.natAdd (3*(n/16)))) = vSlot n j := by
    funext k
    apply Fin.ext
    change 4 * (3 * (n/16) + j.val) + k.val = 12*(n/16) + 4*j.val + k.val
    omega
  unfold finalPair active
  rw [arrows_to_swap, h]
  rfl

end
end ShuffleCS
