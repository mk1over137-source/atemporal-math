/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Cube
import Rigidity.KornCube

/-!
# Relating `Korn.Q` to the shared sup-norm cubes

`Rigidity.Korn.Q n r = (0, r)ⁿ` is the open cube of half-side `r/2` centred at `(r/2, …, r/2)`.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

namespace Rigidity

/-- The centre `(r/2, …, r/2)` of the cube `(0, r)ⁿ`. -/
noncomputable def cubeCenter (n : ℕ) (r : ℝ) : E n := WithLp.toLp 2 fun _ => r / 2

lemma Korn.Q_eq_cube (n : ℕ) (r : ℝ) : Korn.Q n r = cube (cubeCenter n r) (r / 2) := by
  ext x
  simp only [Korn.Q, cube, cubeCenter, Set.mem_ofPred_eq, abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end Rigidity
