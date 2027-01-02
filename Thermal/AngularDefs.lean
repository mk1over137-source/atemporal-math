/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.ShiftCircle
public import Thermal.ShiftPolynomial
public import Thermal.Chords

@[expose] public section

/-!
# Smooth perturbations of the circular weight

The drift uses a real denominator. Its numerator reverses sign under
a transposition, making the weak form regular even at collisions.
-/

open scoped ComplexConjugate

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

/-- Rotate only the designated coordinate. -/
def rot (i : Fin n) (t : ℝ) (x : Fin n → Circle) : Fin n → Circle :=
  Pi.mulSingle i (Circle.exp t) * x

/-- A positive perturbation of every squared chord. -/
def smoothWeight (γ ε : ℝ) (x : Fin n → Circle) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 2 + ε) ^ γ

/-- The pair contribution to the logarithmic derivative, divided by iγ. -/
def drift (ε : ℝ) (z w : Circle) : ℂ :=
  (conj ((z : ℂ) - w) * ((z : ℂ) + w)) / ((dist z w ^ 2 + ε : ℝ) : ℂ)

end Thermal.Angle
