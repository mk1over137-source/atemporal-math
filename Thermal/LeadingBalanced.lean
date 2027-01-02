/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDefs

@[expose] public section

/-!
# Balanced coordinates and the three integrals in the leading coefficient
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- The balanced singleton density. -/
def balancedA (x : ℝ) : Circle → ℝ := poissonP (poleAt x)

/-- The balanced heavy density, of mass m. -/
def balancedC (m : ℕ) (x : ℝ) (z : Circle) : ℝ := m * poissonP (-poleAt x) z

/-- The common reference intensity in the potential and energy. -/
def balancedPool (m : ℕ) (x : ℝ) : Circle → ℝ := pool m (poleAt x) (-poleAt x)

/-- The two-reference Gibbs weight including the threshold prefactor. -/
def balancedW (ν : Measure Circle) (m : ℕ) (γ x : ℝ) (s : Circle → ℝ)
    (y : Fin (m + 1) → Circle) : ℝ :=
  exp (threshold (m + 1) γ) * weight ν γ (balancedPool m x) s y

/-- Weight on configurations whose singleton count differs from one. -/
def capMass (ν : Measure Circle) (m : ℕ) (γ x t : ℝ) (s : Circle → ℝ) : ℝ :=
  ∫ y in badCount (m + 1) (Metric.ball (1 : Circle) t),
    balancedW ν m γ x s y ∂configBase ν (m + 1)

/-- Complement of the two open caps of chord radius δ. -/
def beltG (δ : ℝ) : Set Circle := (Metric.ball 1 δ ∪ Metric.ball (-1) δ)ᶜ

/-- Optimal intensity on the belt between the caps. -/
def beltS (m : ℕ) (γ x : ℝ) (z : Circle) : ℝ :=
  (balancedA x z ^ γ + balancedC m x z ^ γ) ^ γ⁻¹

/-- A single point in the belt, with every other label in the negative cap. -/
def beltA {m : ℕ} (δ : ℝ) (i : Fin (m + 1)) : Set (Fin (m + 1) → Circle) :=
  {y | y i ∈ beltG δ ∧ ∀ j, others i y j ∈ Metric.ball (-1) δ}

/-- A single point in the belt, one in the positive cap and the rest in the negative cap. -/
def beltC {m : ℕ} (δ : ℝ) (i : Fin (m + 1)) (j : Fin m) : Set (Fin (m + 1) → Circle) :=
  {y | y i ∈ Metric.ball 1 δ ∧ others i y j ∈ beltG δ ∧
    ∀ k, k ≠ j → others i y k ∈ Metric.ball (-1) δ}

/-- The two disjoint classes of single-belt events at small aperture. -/
def beltE (m : ℕ) (δ : ℝ) : Set (Fin (m + 1) → Circle) :=
  (⋃ i, beltA δ i) ∪ ⋃ i, ⋃ j, beltC δ i j

/-- Value of the one-point approximation to the single-belt weight. -/
def beltMass (ν : Measure Circle) (m : ℕ) (γ x δ : ℝ) (s : Circle → ℝ) : ℝ :=
  ∫ z in beltG δ, (balancedA x z ^ γ + balancedC m x z ^ γ) * s z ^ (1 - γ) ∂ν

/-- Normalized mass with temperature converging to or below the transition. -/
def capLimit (ν : Measure Circle) (m : ℕ) : Prop :=
  ∀ (γ x t : ℕ → ℝ) (g : ℝ), 0 < g → g ≤ 1 / 2 →
    Tendsto γ atTop (𝓝 g) → Tendsto x atTop atTop →
    (∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) →
    Tendsto (fun k => capMass ν m (γ k) (x k) (t k) (balancedPool m (x k)) /
      profile (m + 1) (γ k) (x k)) atTop (𝓝 1)

/-- The localized integral of the optimizing surplus above the transition.
The aperture is chosen before the final width cutoff. -/
def beltLimit (ν : Measure Circle) (m : ℕ) : Prop :=
  ∀ (γ x : ℕ → ℝ) (g : ℝ), 1 / 2 < g → g < 1 →
    Tendsto γ atTop (𝓝 g) → Tendsto x atTop atTop →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      |γ k * (∫ z in beltG δ, beltS m (γ k) (x k) z - balancedPool m (x k) z ∂ν) /
        width (x k) - belt (m + 1) g| ≤ ε

/-- Replacement of the bulk factors by their matched values in single-belt events. -/
def beltTransfer (ν : Measure Circle) (m : ℕ) : Prop :=
  ∀ (γ x : ℕ → ℝ) (g δ : ℝ) (s : ℕ → Circle → ℝ),
    1 / 2 < g → g < 1 → 0 < δ → δ < 1 / 4 →
    Tendsto γ atTop (𝓝 g) → Tendsto x atTop atTop →
    (∀ᶠ k in atTop, Measurable (s k) ∧ (∀ z, 0 ≤ s k z) ∧ Integrable (s k) ν) →
    Tendsto (fun k => ∫ z, |s k z - balancedPool m (x k) z| ∂ν) atTop (𝓝 0) →
    (∃ C : ℝ, ∀ᶠ k in atTop, (∫ z in beltG δ, s k z ∂ν) ≤ C * width (x k)) →
    Tendsto (fun k =>
      ((∫ y in beltE m δ, balancedW ν m (γ k) (x k) (s k) y ∂configBase ν (m + 1)) -
        beltMass ν m (γ k) (x k) δ (s k)) / width (x k)) atTop (𝓝 0)

end Thermal.Stability.Rate.Leading
