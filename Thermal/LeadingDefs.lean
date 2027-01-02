/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectControl

@[expose] public section

/-!
# Leading term for the strictly positive gap supremum
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

section

attribute [local instance high] Thermal.two_at_least_two

/-- The factor for a missing singleton. The parameter is half the inverse temperature. -/
def missing (n : ℕ) (γ : ℝ) : ℝ :=
  let m : ℝ := n - 1
  m ^ (1 - γ) / n *
    (Gamma (1 + n * γ) * Gamma (1 - 2 * γ) /
      (Gamma (1 + γ) * Gamma (1 - γ) * Gamma (1 + (m - 1) * γ)))

/-- The factor for two labels on the singleton side. -/
def extra (n : ℕ) (γ : ℝ) : ℝ :=
  ((n : ℝ) - 1) ^ γ / (2 * cos (π * γ))

/-- The beta integral on the upper side of the transition. -/
def belt (n : ℕ) (γ : ℝ) : ℝ :=
  let z := 1 - 1 / (2 * γ)
  2 * (1 - γ) * √((n : ℝ) - 1) / π * (Gamma z ^ 2 / Gamma (2 * z))

/-- The additive entropy offset at width exp(-x/2). -/
def offset (n : ℕ) (γ : ℝ) : ℝ :=
  let m : ℝ := n - 1
  log (Gamma (1 + γ * n) / (n * Gamma (1 + γ) * Gamma (1 + γ * m))) -
    (1 + m * γ) * ((m - 1) * log (m - 1) + (m + 1) * log (m + 1) - 2 * m * log m)

/-- Profile in the log-width coordinate x. -/
def profile (n : ℕ) (γ x : ℝ) : ℝ :=
  if γ < 1 / 2 then (missing n γ + extra n γ) * (exp (-γ * x) - width x)
  else if γ = 1 / 2 then √((n : ℝ) - 1) / π * (x * width x)
  else belt n γ * (width x - exp (-γ * x))

/-- Matched expression as a function of the actual cutoff. -/
def prediction (n : ℕ) (γ t : ℝ) : ℝ := profile n γ (t - offset n γ)

/-- Coefficient of the original scale at fixed parameter. -/
def leading (n : ℕ) (γ : ℝ) : ℝ :=
  if γ < 1 / 2 then (missing n γ + extra n γ) * exp (γ * offset n γ)
  else if γ = 1 / 2 then √((n : ℝ) - 1) / π * exp (offset n γ / 2)
  else belt n γ * exp (offset n γ / 2)

/-- Moving-parameter estimate on approaching the transition. -/
def window (n : ℕ) (γ t : ℝ) : ℝ :=
  let x := t - offset n γ
  2 * √((n : ℝ) - 1) / π *
    (if γ = 1 / 2 then (x / 2) * width x else (width x - exp (-γ * x)) / (2 * γ - 1))

end

/-- Sharp estimate on any individual centred competitor with large joint entropy.
The coordinate x and the joint entropy are compared in the required direction. -/
def fittedUpper (ν : Measure Circle) (n : ℕ) (a b : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ T : ℝ, ∀ γ ∈ Icc a b,
    ∀ P : (Fin n → Circle) → ℝ, ∀ ρ : Circle → ℝ, admissible ν P ρ →
    T ≤ Stability.joint ν γ P → deficit ν γ P ρ < threshold n γ →
    ∃ x : ℝ, Stability.joint ν γ P ≤ x + offset n γ + η ∧
      threshold n γ - deficit ν γ P ρ ≤ (1 + η) * profile n γ x

/-- One centred trial for each sufficiently large log-width coordinate. -/
def realizingTrials (ν : Measure Circle) (n : ℕ) (a b : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ γ ∈ Icc a b, ∀ x : ℝ, X ≤ x →
    ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ), admissible ν P ρ ∧
      x + offset n γ - η ≤ Stability.joint ν γ P ∧
      (1 - η) * profile n γ x ≤ threshold n γ - deficit ν γ P ρ

/-- Relative convergence with common cutoff, including positivity and finiteness. -/
def compactLimit (ν : Measure Circle) (N : ℕ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ n : ℕ, 2 ≤ n → n ≤ N →
    ∀ γ ∈ Icc a b, ∀ t : ℝ, T ≤ t →
      (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧ 0 < prediction n γ t ∧
      |sSup (gaps ν n γ t) / prediction n γ t - 1| < ε

/-- Fixed temperature, with the scale from the earlier theorem. -/
def fixedLimit (ν : Measure Circle) (n : ℕ) (γ : ℝ) : Prop :=
  0 < leading n γ ∧ Tendsto (fun t => sSup (gaps ν n γ t) / scale γ t)
    atTop (𝓝 (leading n γ))

section

attribute [local instance high] Thermal.two_at_least_two

/-- No boundedness condition on the product of the displacement and cutoff. -/
def movingLimit (ν : Measure Circle) (n : ℕ) : Prop :=
  ∀ γ t : ℕ → ℝ, (∀ i, γ i ∈ Ioo (0 : ℝ) 1) → Tendsto γ atTop (𝓝 (1 / 2)) →
    Tendsto t atTop atTop →
    Tendsto (fun i => sSup (gaps ν n (γ i) (t i)) / window n (γ i) (t i)) atTop (𝓝 1)

end

end Thermal.Stability.Rate.Leading
