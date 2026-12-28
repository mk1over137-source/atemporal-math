module

public import FccSpec
public import Mathlib.Analysis.Calculus.Taylor

/-! Interaction and variational specifications. -/

@[expose] public section

open Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace Fcc

def admissible (κ α : ℝ) (V : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 V (Set.Ici 0) ∧
  (∀ b : ℝ, 1 + α ≤ b → AbsolutelyContinuousOnInterval (deriv V) (1 + α) b) ∧
  V 1 = -1 ∧ Tendsto V atTop (𝓝 0) ∧
  (∀ r ∈ Set.Icc 0 (1 - α), α⁻¹ ≤ V r) ∧
  (∀ t : ℝ, |t| ≤ α → -1 + deriv V 1 * t + κ * t ^ 2 ≤ V (1 + t)) ∧
  (∀ᵐ r ∂volume.restrict (Set.Icc (1 + α) (Real.sqrt (7 / 2))),
    |deriv (deriv V) r| ≤ α ^ ((1 : ℝ) / 4)) ∧
  (∀ᵐ r ∂volume.restrict (Set.Ici (Real.sqrt (7 / 2))),
    |deriv (deriv V) r| ≤ α * (r ^ 10)⁻¹) ∧
  Real.sqrt α ≤ V (Real.sqrt (8 / 3)) - 3 * V (Real.sqrt 3) ∧
  HasSum (fun v : Vec => ‖v.val‖ * deriv V ‖v.val‖) 0

def nonemptyClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ ∀ α : ℝ, 0 < α → α < min a (1 / 10) →
    ∃ V : ℝ → ℝ, admissible κ α V ∧ (∀ n : ℕ, ContDiff ℝ n V) ∧
      ∀ r : ℝ, 3 ≤ r → V r = -d * α * (r ^ 8)⁻¹

def excesses (V : ℝ → ℝ) (N : ℕ) : Set ℝ :=
  {t | ∃ X : Finset Point, X.card = N ∧ t = energy V X - N * bulk V}

def finiteClaim (V : ℝ → ℝ) (c C : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → (excesses V N).Nonempty ∧ BddBelow (excesses V N) ∧
    c * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ sInf (excesses V N) ∧
    sInf (excesses V N) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3)

def ballClaim (V : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R →
    ∃ X : Finset Point, ↑X = lattice ∩ Metric.closedBall (0 : Point) R ∧
      X.Nonempty ∧ |energy V X / X.card - bulk V| < ε

abbrev BasisMap := Point ≃ₗ[ℝ] Point

def validBasis (A : BasisMap) (B : Finset Point) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin 3 → ℤ, x - y = A (grid z) → x = y

def crystal (A : BasisMap) (B : Finset Point) : Set Point :=
  {y | ∃ x ∈ B, ∃ z : Fin 3 → ℤ, y = x + A (grid z)}

def outgoing (V : ℝ → ℝ) (P : Set Point) (x : Point) (y : P) : ℝ :=
  if y.val = x then 0 else V (dist x y.val)

def periodEnergy (V : ℝ → ℝ) (A : BasisMap) (B : Finset Point) : ℝ :=
  (∑ x ∈ B, ∑' y, outgoing V (crystal A B) x y) / (2 * (B.card : ℝ))

def periodicClaim (V : ℝ → ℝ) : Prop :=
  ∀ (A : BasisMap) (B : Finset Point), validBasis A B →
    (∀ x ∈ B, Summable (outgoing V (crystal A B) x)) ∧
    bulk V ≤ periodEnergy V A B ∧
    (periodEnergy V A B = bulk V ↔
      ∃ (R : Point ≃ₗᵢ[ℝ] Point) (p : Point), crystal A B = (fun x => p + R x) '' lattice)

def coercive (V : ℝ → ℝ) (α L c : ℝ) : Prop :=
  ∀ X : Finset Point, X.Nonempty → separated α X →
    c * (missing α X + Real.sqrt α * hexCount α L X + strain α X) ≤
      energy V X - X.card * bulk V

def mainClaim : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      Summable (fun v : Vec => V ‖v.val‖) ∧
        finiteClaim V c C ∧ ballClaim V ∧ periodicClaim V

def coerciveClaim : Prop :=
  ∃ L : ℝ, 16 < L ∧ ∀ κ : ℝ, 0 < κ → ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      coercive V α L c

end Fcc
