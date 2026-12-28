/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# Basic definitions

Common notation for the formalization of the lecture notes on Korn's inequality and
geometric rigidity.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

namespace Rigidity

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! Shortcut instance. In Mathlib v4.36.0 the instance search for `ContinuousSMul ℝ (E n)` first
tries `ProperSMul.toContinuousSMul`, whose failing unification takes about one second; several
proofs then exceed the heartbeat limit. -/

instance instContinuousSMulE (n : ℕ) : ContinuousSMul ℝ (E n) := inferInstance

end Rigidity
