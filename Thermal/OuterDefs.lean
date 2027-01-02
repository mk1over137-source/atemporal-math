/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-!
# Analytic factors and their Euler series

Positive frequencies use ordinary natural-number indices, including zero.
The two summability fields control the value and the Euler derivative.
-/

noncomputable section

namespace Thermal.Outer

/-- A one-sided absolutely convergent Fourier series with absolutely
convergent first derivative. -/
structure Series (f : Circle → ℂ) where
  /-- Taylor coefficients beginning at the constant term. -/
  coeff : ℕ → ℂ
  finite : Summable fun k => ‖coeff k‖
  degree : Summable fun k : ℕ => (k : ℝ) * ‖coeff k‖
  eval : ∀ z : Circle, HasSum (fun k : ℕ => coeff k * (z : ℂ) ^ k) (f z)

/-- Radial derivative times the variable, evaluated at a boundary point. -/
def Series.euler {f : Circle → ℂ} (a : Series f) (z : Circle) : ℂ :=
  ∑' k : ℕ, (k : ℂ) * a.coeff k * (z : ℂ) ^ k

/-- An analytic logarithm, its exponential and the reciprocal exponential
realizing a positive boundary density. -/
structure Factor (p : Circle → ℝ) where
  /-- Analytic half of the real boundary logarithm. -/
  g : Circle → ℂ
  /-- One-sided series for the logarithm. -/
  a : Series g
  /-- One-sided series for the factor. -/
  b : Series (fun z => Complex.exp (g z))
  /-- One-sided series for the inverse factor. -/
  inv : Series (fun z => Complex.exp (-g z))
  modulus : ∀ z, ‖Complex.exp (g z)‖ ^ 2 = p z
  scale : ∀ z, b.euler z = Complex.exp (g z) * a.euler z

end Thermal.Outer
