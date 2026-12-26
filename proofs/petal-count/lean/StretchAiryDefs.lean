/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Test functions for the exact constant of the stretched exponential

After the rescaling `x = v / (4 s)^{1/3}` the queue width `v` of the stage walk after `s` steps
sees the operator `f ↦ f'' - x f` on the half line `x ≥ 0` with an absorbing end at `0`.
`Super lam f` says that `f` is a strict positive supersolution for the growth rate `lam`, and
`Sub lam g` that `g` is a strict subsolution where it is positive, which happens only on a bounded
part of the half line.
-/

namespace Stretched

/-- The factor `3 (3/16)^{1/3}` in front of the zero of the Airy function. -/
noncomputable def airyScale : ℝ := 3 * (3/16) ^ ((1:ℝ)/3)

/-- A strict positive supersolution: a rapidly decaying smooth function plus a constant. -/
structure Super (lam : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 f
  tail : ∃ η : ℝ, 0 < η ∧ ∀ k i : ℕ, i ≤ 3 → ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x →
    (1 + x)^k * |iteratedDeriv i (fun y => f y - η) x| ≤ C
  pos : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → c ≤ f x
  ineq : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → deriv (deriv f) x + c * (1 + x) ≤ (x - lam) * f x

/-- A strict subsolution where it is positive, which happens only on a bounded part of `x ≥ 0`. -/
structure Sub (lam : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 g
  zero : g 0 = 0
  bounded : ∃ X : ℝ, 0 < X ∧ (∀ x : ℝ, X ≤ x → g x ≤ 0) ∧ ∃ x : ℝ, 0 < x ∧ x < X ∧ 0 < g x
  ineq : ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, 0 ≤ x → 0 < g x →
    (x - lam) * g x + κ ≤ deriv (deriv g) x

/-- `A` is a solution of Airy's equation that is positive and bounded on `(a, ∞)` and vanishes
at `a`. The pair is unique up to a positive factor of `A`. The textbook function `Ai` with its
largest zero is such a pair. Mathlib does not define `Ai`, so this last fact is not a Lean
statement. -/
structure IsAiry (A : ℝ → ℝ) (a : ℝ) : Prop where
  smooth : ContDiff ℝ 3 A
  equation : ∀ x : ℝ, deriv (deriv A) x = x * A x
  zero : A a = 0
  pos : ∀ x : ℝ, a < x → 0 < A x
  bounded : ∃ C : ℝ, ∀ x : ℝ, a ≤ x → A x ≤ C

end Stretched
