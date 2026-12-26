/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleArrows
import ShuffleReciprocal

/-! # Conditional law of the ordered two-arrow statistic on actual tours -/

open Equiv CassonGauss EightTrials Finset Trigap
open scoped BigOperators
namespace ShuffleCS
noncomputable section
variable {n N : ℕ}

/-- The first 4N complete blocks. Up to fifteen vertices can follow these. -/
def front (h : N ≤ n/16) : Fin (3*N+N) ↪o Block n :=
  Fin.castLEOrderEmb (by omega)

variable (h : N ≤ n/16)

/-- A shuffle of U followed by independent changes of the middle pairs in U and V. -/
def reroute (y : Experiment (3*N) (Fin N)) : Perm (Perm (Fin n)) :=
  (whole rfl (spread (front h) y.1)).trans (flips rfl (pad (front h) (Fin.append y.2.1 y.2.2)))

variable (ω : Perm (Fin n)) (C : Cross (Fin n)) (tie : Tie n)

/-- The score for a fixed initial ordering, averaged below over shuffles and bits. -/
def scoreTour (y : Experiment (3*N) (Fin N)) : ℝ :=
  tourSum C tie (reroute h y ω)

theorem arrow_tour :
    ArrowExpansion (front h) (scoreTour h ω C tie)
      (arrows rfl (transpose C) ω) (arrows rfl C ω) := by
  intro π
  obtain ⟨R,hR,he⟩ := expansion_blocks rfl (spread (front h) π) ω C tie
  exact ⟨R,hR,fun _ _ => he _⟩

theorem uniform_tour (y : Experiment (3*N) (Fin N)) (f : ℝ → ℂ) :
    (𝔼 v, f (scoreTour h v C tie y)) = 𝔼 v, f (tourSum C tie v) :=
  Fintype.expect_equiv (reroute h y) _ _ (fun _ => rfl)

end
end ShuffleCS
