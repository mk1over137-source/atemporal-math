/-
Copyright (c) 2027 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
module

public import Mathlib

@[expose] public section

/-!
# The free-energy gap for the centred circular log gas

Write β = 2γ. The Haar measure ν has mass 2π. The law on labelled
configurations need not be symmetric. Its one-body intensity has mass n.
The object of study is the supremum of the set of gaps defined below.

The main theorem gives a relative equivalent for bounded n and γ in a
compact subinterval of (0,1), the exact coefficient at fixed γ and the
transition law for all sequences approaching 1/2. The remaining six
statements delimit uniformity. The statement placeholders are for
Comparator only. Solution imports the proofs and never imports this file.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal

section

variable {X : Type*} [MeasurableSpace X] {N : ℕ}

/-- The sum of the n coordinate laws has density ρ with respect to ν. -/
def HasSummedMarginal (μ : Measure (Fin N → X)) (ν : Measure X)
    (P : (Fin N → X) → ℝ) (ρ : X → ℝ) : Prop :=
  ∑ i, (μ.withDensity fun x ↦ ENNReal.ofReal (P x)).map (fun x ↦ x i) =
    ν.withDensity fun y ↦ ENNReal.ofReal (ρ y)

end

section

variable {X : Type*} {n : ℕ} [MetricSpace X]

/-- Sum of the negative log distances over unordered pairs. -/
def pairSum (x : Fin n → X) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, -log (dist (x i) (x j))

end

/-- Logarithmic potential of a density with respect to angle measure. -/
def circlePotential (ν : Measure Circle) (ρ : Circle → ℝ) (x : Circle) : ℝ :=
  ∫ y, ρ y * -log (dist x y) ∂ν

/-- A common witness for real numerals in the statement and the proof modules. -/
theorem two_at_least_two : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩

section

attribute [local instance high] Thermal.two_at_least_two

/-- Angle normalization using the circular Dyson integral. -/
def angleCost (n : ℕ) (γ : ℝ) :=
  γ * n * log (2 * π) + log (Gamma (1 + γ * n) / Gamma (1 + γ) ^ n)

end

/-- Sharp free-energy constant for n particles. -/
def dysonCost (n : ℕ) (γ : ℝ) :=
  angleCost n γ + (1 - γ) * n * log n

namespace Stability

/-- Nonnegative joint and summed densities with unit joint mass and finite integrals. -/
structure CircleData {n : ℕ} (ν : Measure Circle)
    (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ) : Prop where
  hρ : Measurable ρ
  h0 : ∀ x, 0 ≤ ρ x
  hP : Measurable P
  hp : ∀ x, 0 ≤ P x
  hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ
  h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1
  hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν)
  hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν)
  hS : Integrable (fun y => ρ y * log (ρ y)) ν

section

attribute [local instance high] Thermal.two_at_least_two

/-- Relative entropy of the joint law against the circular ensemble, expanded
on the finite branch. -/
def joint {n : ℕ} (ν : Measure Circle) (γ : ℝ) (P : (Fin n → Circle) → ℝ) : ℝ :=
  let μ := Measure.pi (fun _ : Fin n => ν)
  2 * γ * (∫ x, P x * pairSum x ∂μ) + (∫ x, P x * log (P x) ∂μ) +
    angleCost n γ + (1 - γ) * n * log (2 * π)

end

section

attribute [local instance high] Thermal.two_at_least_two

/-- Free energy measured from its sharp lower bound. -/
def deficit {n : ℕ} (ν : Measure Circle) (γ : ℝ) (P : (Fin n → Circle) → ℝ)
    (ρ : Circle → ℝ) : ℝ :=
  let μ := Measure.pi (fun _ : Fin n => ν)
  2 * γ * (∫ x, P x * pairSum x ∂μ) + (∫ x, P x * log (P x) ∂μ) -
    (γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) +
     (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) - dysonCost n γ)

end

namespace Rate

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

/-- A centred admissible joint density with its summed marginal. -/
def admissible {n : ℕ} (ν : Measure Circle) (P : (Fin n → Circle) → ℝ)
    (ρ : Circle → ℝ) : Prop :=
  CircleData ν P ρ ∧ (∫ z, ρ z • (z : ℂ) ∂ν) = 0

/-- The strictly positive gaps with joint relative entropy at least t. -/
def gaps (ν : Measure Circle) (n : ℕ) (γ t : ℝ) : Set ℝ :=
  {g | ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
    admissible ν P ρ ∧ t ≤ joint ν γ P ∧ 0 < g ∧ g = threshold n γ - deficit ν γ P ρ}

namespace Leading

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

/-- All three normalizations, with explicit compact ranges. -/
theorem leading_term (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) :
    (∀ (N : ℕ) (a b : ℝ), 0 < a → b < 1 → compactLimit ν N a b) ∧
    (∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 → fixedLimit ν n γ) ∧
    (∀ n : ℕ, 2 ≤ n → movingLimit ν n) := by sorry

/-- The matched prediction itself is too large in the limit of many particles. -/
theorem count_ceiling (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (γ : ℝ) (hγ : 0 < γ) (hg : γ < 1) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 0 < prediction n γ t ∧
      sSup (gaps ν n γ t) < prediction n γ t / 2 := by sorry

/-- The matched prediction fails at inverse temperature t to the minus two. -/
theorem small_temperature_parameter (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
      let γ := 1 / (2 * t ^ 2)
      γ ∈ Ioo (0 : ℝ) 1 ∧ 0 < prediction n γ t ∧
        sSup (gaps ν n γ t) < (1 - ε) * prediction n γ t := by sorry

/-- No multiple independent of the count works, even at a fixed interior temperature. -/
theorem count_obstruction (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (γ : ℝ) (hγ : 0 < γ) (hg : γ < 1)
    (C : ℝ) (hc : 0 < C) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ C * scale γ t < sSup (gaps ν n γ t) := by sorry

/-- No single multiple of the three orders even with temperature-dependent onset. -/
theorem critical_obstruction (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ γ : ℝ in 𝓝[≠] (1 / 2), γ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ C * scale γ t < sSup (gaps ν n γ t) := by sorry

/-- Arbitrarily late cutoffs at which a uniform upper bound fails on both sides. -/
theorem no_common_upper (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) (C : ℝ) (hc : 0 < C) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ ∀ᶠ γ : ℝ in 𝓝[≠] (1 / 2),
      γ ∈ Ioo (0 : ℝ) 1 ∧ ∃ g ∈ gaps ν n γ t, C * scale γ t < g := by sorry

/-- A uniform positive lower multiple fails at any prescribed cutoff. -/
theorem no_common_lower (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝[<] 1, 0 < γ ∧
      (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧ sSup (gaps ν n γ t) < c * scale γ t := by sorry

end Leading
end Rate
end Stability
end Thermal
