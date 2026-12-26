/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import RunMass
import RunCount
import RunCancel

/-! # Uniform second moment over permutations of any straight configuration -/

namespace StraightTour

theorem second_moment : ∃ B : ℝ, 0 < B ∧ Second B := by
  obtain ⟨C,hC,h⟩ := count
  exact ⟨C,hC,fun hn x => (second_le x).trans (h hn)⟩

end StraightTour
