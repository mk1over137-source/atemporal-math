/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! # A global quartic majorant for cosine -/

namespace FourWalk

theorem cos_upper (x : ℝ) : Real.cos x ≤ 1 - x^2/8 + x^4/8 := by
  linarith only [Real.cos_le_one_sub_sq_div_two_add_pow_four x, sq_nonneg x, sq_nonneg (x^2)]

end FourWalk
