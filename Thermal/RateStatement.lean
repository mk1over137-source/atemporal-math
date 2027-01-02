/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabFrame

@[expose] public section

/-!
# The entropy tail in the splitting problem

All laws refer to the same angular measure. We allow every labelled density in
the specified class. In particular, the joint laws need not be symmetric.
-/

open MeasureTheory Real

noncomputable section

namespace Thermal.Stability.Rate

/-- Cost of separating one particle, with the choice of its label removed. -/
def threshold (n : ℕ) (γ : ℝ) : ℝ :=
  dysonCost n γ - dysonCost 1 γ - dysonCost (n - 1) γ - log n

section

attribute [local instance high] Thermal.two_at_least_two

/-- The small angular scale when the logarithmic width parameter is x. -/
def width (x : ℝ) : ℝ := exp (-x / 2)

/-- Tail comparison function, including the critical linear factor. -/
def scale (γ t : ℝ) : ℝ :=
  if γ < 1 / 2 then exp (-γ * t)
  else if γ = 1 / 2 then (1 + t) * width t
  else width t

end

/-- Size of the core truncation loss in the trial estimate. -/
def loss (γ x : ℝ) : ℝ := if γ ≤ 1 / 2 then width x else 0

/-- A centred admissible joint density with its summed marginal. -/
def admissible {n : ℕ} (ν : Measure Circle) (P : (Fin n → Circle) → ℝ)
    (ρ : Circle → ℝ) : Prop :=
  CircleData ν P ρ ∧ (∫ z, ρ z • (z : ℂ) ∂ν) = 0

/-- The strictly positive gaps with joint relative entropy at least t. -/
def gaps (ν : Measure Circle) (n : ℕ) (γ t : ℝ) : Set ℝ :=
  {g | ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
    admissible ν P ρ ∧ t ≤ joint ν γ P ∧ 0 < g ∧ g = threshold n γ - deficit ν γ P ρ}

/-- The rate for one parameter pair with nonempty, bounded tails. -/
def sharpOrder (ν : Measure Circle) (n : ℕ) (γ : ℝ) : Prop :=
  ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, T ≤ t →
    (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧
    c * scale γ t ≤ sSup (gaps ν n γ t) ∧ sSup (gaps ν n γ t) ≤ C * scale γ t

/-- The full, unconditional mathematical target as a proposition. -/
def endpoint : Prop :=
  ∀ (ν : Measure Circle) [ν.IsHaarMeasure], ν.real Set.univ = 2 * π →
    ∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 → sharpOrder ν n γ

/-- The two estimates before scalar absorption. The expression at p = 0 has
zero contribution by multiplication, independently of the totalized log. -/
def charge (γ c C x g H p Z : ℝ) : Prop :=
  0 ≤ H ∧ 0 ≤ p ∧ 0 ≤ Z ∧ (0 < p → 0 < Z) ∧
  g + c * H + p * log (p / Z) ≤ C * (width x + p) ∧
  Z ≤ C * (scale γ x + width x ^ γ * (H + p) ^ (1 - γ))

/-- First analytic obligation. A cap decomposition and the return to the
centred frame provide this data, uniformly for the parameters in question. -/
def cuts (ν : Measure Circle) (n : ℕ) (γ : ℝ) : Prop :=
  ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
    admissible ν P ρ → T ≤ joint ν γ P → deficit ν γ P ρ < threshold n γ →
    ∃ x H p Z : ℝ, 1 ≤ x ∧
      charge γ c C x (threshold n γ - deficit ν γ P ρ) H p Z ∧
      joint ν γ P ≤ x + C * (1 + p * x)

/-- Second analytic obligation. Admissible trial laws at every large width
parameter with an exponential gain and a lower entropy estimate. -/
def trials (ν : Measure Circle) (n : ℕ) (γ : ℝ) : Prop :=
  ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, T ≤ x →
    ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ), admissible ν P ρ ∧
      x - C ≤ joint ν γ P ∧
      1 + c * scale γ x - C * loss γ x ≤ exp (threshold n γ - deficit ν γ P ρ)

/-- Upper scalar step, including control of the residual probability. -/
def absorption (γ : ℝ) : Prop :=
  ∀ c C : ℝ, 0 < c → 0 < C → ∃ R : ℝ, 0 < R ∧
    ∀ x g H p Z : ℝ, 1 ≤ x → 0 < g → charge γ c C x g H p Z →
      g ≤ R * scale γ x ∧ p ≤ R * scale γ x

/-- Return from logarithmic width to the entropy threshold. -/
def transfer (γ : ℝ) : Prop :=
  ∀ C R : ℝ, 0 < C → 0 < R → ∃ B : ℝ, 0 < B ∧
    ∀ x p t : ℝ, 1 ≤ x → 0 ≤ p → p ≤ R * scale γ x → 1 ≤ t →
      t ≤ x + C * (1 + p * x) → scale γ x ≤ B * scale γ t

/-- Lower scalar step. The shift pays for the possible shortfall in entropy. -/
def recovery (γ : ℝ) : Prop :=
  ∀ c C : ℝ, 0 < c → 0 < C → ∃ b T : ℝ, 0 < b ∧
    ∀ t g : ℝ, T ≤ t →
      1 + c * scale γ (t + C) - C * loss γ (t + C) ≤ exp g →
      0 < g ∧ b * scale γ t ≤ g

end Thermal.Stability.Rate
