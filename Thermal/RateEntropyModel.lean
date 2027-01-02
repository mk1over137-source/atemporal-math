/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEntropyIdentity

@[expose] public section

/-!
# Finite logarithmic corrections
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The split correction at an integer is the nonlinear part of the
Dyson cost after subtracting log factorial. -/
def splitAdjust (γ x : ℝ) : ℝ :=
  log (Gamma (1 + γ * x)) - log (Gamma (1 + x)) + (1 - γ) * (x * log x)

/-- Bounded-interval curvature retained from the first summand. -/
def splitModulus (γ R : ℝ) : ℝ := eulerMargin R * (1 - γ) / R

theorem splitModulus_pos {γ R : ℝ} (hg : γ < 1) (hR : 0 < R) :
    0 < splitModulus γ R :=
  div_pos (mul_pos (eulerMargin_pos hR) (sub_pos.mpr hg)) hR

/-- Subtract a quadratic before taking the Euler limit. -/
def eulerCorrect (N : ℕ) (γ c x : ℝ) : ℝ :=
  eulerLog N γ x - eulerLog N 1 x + (1 - γ) * (x * log x) - c * x ^ 2 / 2

/-- Interior derivative of the corrected approximation. -/
def eulerFirst (N : ℕ) (γ c x : ℝ) : ℝ :=
  eulerD N γ x - eulerD N 1 x + (1 - γ) * (log x + 1) - c * x

/-- Interior second derivative of the corrected approximation. -/
def eulerSecond (N : ℕ) (γ c x : ℝ) : ℝ :=
  eulerDD N γ x - eulerDD N 1 x + (1 - γ) * x⁻¹ - c
end Thermal.Stability.Rate
