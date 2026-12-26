/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Four independent sums of differences of fair bits -/
namespace FourWalk
open scoped BigOperators
noncomputable section

/-- The two bits of one difference, read in order. -/
abbrev Pair := Bool × Bool

/-- Sample space for a single sum. -/
abbrev Sample (m : ℕ) := Fin m → Pair

/-- Difference of the first and second bit. -/
def delta (b : Pair) : ℝ := (if b.1 then 1 else 0) - (if b.2 then 1 else 0)

/-- Sum of independent differences. -/
def walk {m : ℕ} (w : Sample m) : ℝ := ∑ i, delta (w i)

/-- Four independent walks. -/
abbrev Quad (m : ℕ) := Sample m × Sample m × Sample m × Sample m

/-- The surviving monomial in one group. -/
def product {m : ℕ} (w : Quad m) : ℝ :=
  walk w.1 * walk w.2.1 * walk w.2.2.1 * walk w.2.2.2

/-- Real part of the characteristic function in cycles. -/
def T (m : ℕ) (u : ℝ) : ℝ :=
  𝔼 w : Quad m, Real.cos (2 * Real.pi * u * product w)

end
end FourWalk
