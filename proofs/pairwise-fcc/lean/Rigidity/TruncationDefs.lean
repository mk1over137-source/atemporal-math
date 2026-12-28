/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Cube

/-!
# Lipschitz truncation: the bad set

Shared definition for the Lipschitz truncation theorem (Theorem 3.8, `theo:truncationkp`, of
the lecture notes). Balls are replaced by sup-norm cubes
`Rigidity.cube x r`.

For `Ω ⊆ ℝⁿ`, a function `g ≥ 0` (in the application `g = |Du|^p`), a maximal scale `r0` and a
threshold `t > 0`, `badSet Ω g r0 t` is the set of `x ∈ Ω` such that the average of `g` over
`Ω ∩ cube x r` exceeds `t` for some `r ∈ (0, r0]` (a localized maximal function superlevel set).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set

noncomputable section

namespace Rigidity.Truncation

variable {n : ℕ}

/-- The superlevel set `{M g > t} ∩ Ω` of the (cube-, `Ω`-relative, scale `≤ r0`) maximal
function. -/
def badSet (Ω : Set (E n)) (g : E n → ℝ) (r0 t : ℝ) : Set (E n) :=
  {x | x ∈ Ω ∧ ∃ r ∈ Ioc 0 r0, t * volume.real (Ω ∩ cube x r) < ∫ y in Ω ∩ cube x r, g y}

lemma badSet_subset (Ω : Set (E n)) (g : E n → ℝ) (r0 t : ℝ) : badSet Ω g r0 t ⊆ Ω :=
  fun _ hx => hx.1

end Rigidity.Truncation
