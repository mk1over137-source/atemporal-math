/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorFraction
import MinorFrequency

/-! # Exponential lower tail for the conditional minor probability

For each r ≥ 1 the two positive constants are fixed before n, the graph,
and the projection. The sample conditional on the original ordering has
independent rows and columns, with replacement, exactly as in the lemma.
-/

namespace ExchangeMinor

open Equiv Finset LinkParity EightTrials PlaneNull Real
open scoped BigOperators
noncomputable section

/-- Conditional success threshold for the given sample size. -/
def threshold (r : ℕ) : ℝ := floorRate r / 2

/-- Decay constant in the exceptional probability bound. -/
def rate (r : ℕ) : ℝ := floorRate r ^ 2 / (8 * (1024*r)^2)

theorem threshold_pos (r : ℕ) : 0 < threshold r :=
  div_pos (floorRate_pos r) (by norm_num)

theorem rate_pos {r : ℕ} (hr : 0 < r) : 0 < rate r := by
  unfold rate
  have := floorRate_pos r
  positivity

variable {n r : ℕ}

/-- The minor lemma. Here n ≥ 32r suffices and the leading constant in
the exceptional probability is one. -/
theorem sampled_minors {B : Cross (Fin n)} (h : Witnesses B) (hr : 0 < r)
    (hn : 32*r ≤ n) :
    BlockSampling.uniform {x | frequency B r x < threshold r} ≤ exp (-rate r * n) :=
  exponential_bound (by omega) (by positivity)
    (frequency_swap (by omega) (by omega) B) (floorRate_pos r)
    (frequency_mean h (by omega) (by omega))

/-- One common projection works for every eligible sample size on the
spatial graph, with no bound on the sizes of the integer linking entries. -/
theorem spatial_probability (v : Fin n → Point) (g : Finset (Fin n) → List Side)
    (hv : Function.Injective v)
    (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j))
    (hd : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
      Disjoint e.image f.image) :
    ∃ F J, Realizes v g F J ∧ ∀ r : ℕ, 0 < r → 32*r ≤ n →
      BlockSampling.uniform {x | frequency (pathCross J) r x < threshold r} ≤
        exp (-rate r * n) := by
  obtain ⟨F,J,hf,h⟩ := spatial_minor v g hv hp hd
  exact ⟨F,J,hf,fun _ hr hn => sampled_minors h hr hn⟩

end
end ExchangeMinor
