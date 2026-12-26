/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleCS

/-! # Six independent groups with two final changes of order -/

namespace ShuffleCS
open Convexity Finset ComplexConjugate Trigap
open scoped BigOperators
noncomputable section

/-- The four roles followed by the two ordering vectors. -/
abbrev Six (A B C D S T : Type*) := A × B × C × D × S × T

/-- Two copies of each vector. -/
abbrev Copies (A B C D S T : Type*) :=
  Six (A × A) (B × B) (C × C) (D × D) (S × S) (T × T)

variable {A B C D S T : Type*}

/-- Sixfold mixed difference with the four role differences taken first. -/
def mixed : (Six A B C D S T → ℝ) → Copies A B C D S T → ℝ :=
  prepend (prepend (prepend (prepend (prepend (fun f p => f p.1 - f p.2)))))

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype S] [Fintype T]

/-- The power 64 with arbitrary finite distributions in all six groups. -/
theorem six_laws (a : Law A) (b : Law B) (c : Law C) (d : Law D) (s : Law S) (u : Law T) :
    DifferenceBound 6 (joint a (joint b (joint c (joint d (joint s u)))))
      (joint (joint a a) (joint (joint b b) (joint (joint c c)
        (joint (joint d d) (joint (joint s s) (joint u u)))))) mixed :=
  (((((single u).step s).step d).step c).step b).step a

variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] [Nonempty S] [Nonempty T]

/-- Sixfold Cauchy–Schwarz including the temporary conditioning on Ω. -/
theorem six {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Six A B C D S T → ℝ) (t : ℝ) :
    ∃ r : ℝ, ‖𝔼 ω, 𝔼 x, phase (t * f ω x)‖ ^ 64 ≤ r ∧
      (𝔼 ω, 𝔼 p, phase (t * mixed (f ω) p)) = (r : ℂ) := by
  have h := (six_laws (uniform A) (uniform B) (uniform C) (uniform D) (uniform S)
    (uniform T)).average (uniform Ω) f t
  simpa only [joint_uniform,uniform_mean,show 2 ^ 6 = (64:ℕ) by decide] using h

end
end ShuffleCS
