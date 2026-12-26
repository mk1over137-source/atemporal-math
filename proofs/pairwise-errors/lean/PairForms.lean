/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import Mathlib

/-!
# The two quadratic forms of the certificate for five or more states: definitions

`s = √(1 - 2 / N)`. All other constants are rational functions of `s`. `x` runs over the spectrum of a
positive semidefinite matrix with unit diagonal blocks, so `0 ≤ x ≤ N`.
-/

namespace PairErrors

/-- `1 / N`. -/
noncomputable def cNu (s : ℝ) : ℝ := (1 - s ^ 2) / 2
/-- The number `a`. -/
noncomputable def cA (s : ℝ) : ℝ := (1 + s) ^ 2 / (4 * s)
/-- `a - 1`. -/
noncomputable def cAz (s : ℝ) : ℝ := (1 - s) ^ 2 / (4 * s)
/-- `a - 1 + 1 / N`. -/
noncomputable def cGam (s : ℝ) : ℝ := (1 - s) * (1 + s + 2 * s ^ 2) / (4 * s)
/-- The number `κ`. -/
noncomputable def cKap (s : ℝ) : ℝ := cNu s ^ 2 * (1 - cNu s) / s ^ 2
/-- The number `E₀`. -/
noncomputable def cE (s : ℝ) : ℝ := 4 * cA s * cGam s

/-- The function `k` of the certificate. -/
noncomputable def cK (x : ℝ) : ℝ := if x ≤ 1 then (1 - x) ^ 2 else 0

/-- The function `f` of the certificate. -/
noncomputable def cF (s x : ℝ) : ℝ :=
  if x ≤ 1 then 1 + (2 * cA s - cNu s) * (1 - x) else x⁻¹ - (1 - x⁻¹) * (1 - cNu s - x⁻¹) ^ 2

/-- The form for the inequality (G), as a function of the values `f` and `k`. -/
noncomputable def formG (s l x f k v w u : ℝ) : ℝ :=
  (4 * cA s * (1 - cNu s) ^ 2 * x + cE s * (1 - k) ^ 2 - (1 + 2 * cA s - cNu s - f) ^ 2) * v ^ 2
  + 2 * (cNu s / s * (f - 1) + 2 * cGam s * f * k - cKap s + cE s * (cNu s - k)
      - cGam s * ((1 + s) ^ 2 + 2 + 2 * cNu s / s) * k
      - cNu s * (1 - cNu s) * (1 + s) * (x - 1)) * (v * w)
  + (-4 * cGam s ^ 2 * k ^ 2 - (4 * cGam s * cNu s / s + cE s * (1 - 2 * s - cNu s)) * k
      + cE s * cNu s - cKap s - l * (x - 1)) * w ^ 2
  + 2 * (2 * cGam s * (f - (1 - cNu s) - 2 * cA s * k)) * (v * u)
  + 2 * (2 * cGam s * (cNu s - 2 * cGam s * k)) * (w * u)
  + 4 * cGam s * (1 - cNu s) * u ^ 2

/-- The form for the inequality (T), as a function of the values `f` and `k`. -/
noncomputable def formT (s x f k v w u z : ℝ) : ℝ :=
  formG s (2 * cNu s ^ 3 / s) x f k v w u
  + (1 + s) ^ 2 * (x * (1 - x * f) * (cA s * v + cAz s * w) ^ 2
      + 4 * cGam s * x * k * ((cA s * v + cAz s * w) * ((z - cA s * u) / (1 - cNu s))))
  - cNu s * (((1 - cNu s) * x * (cA s * v + cAz s * w) + cA s * k * v - cA s * v - cGam s * w) ^ 2
      - (z - (1 - cNu s) * w) ^ 2 + cKap s * k * w ^ 2)

end PairErrors
