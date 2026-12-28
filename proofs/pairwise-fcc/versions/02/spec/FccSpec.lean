module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Euclidean definitions for the FCC problem. -/

@[expose] public section

open scoped Classical Topology

noncomputable section

namespace Fcc

abbrev Point := EuclideanSpace ℝ (Fin 3)

def grid (z : Fin 3 → ℤ) : Point := WithLp.toLp 2 fun i => (z i : ℝ)

def lattice : Set Point :=
  {x | ∃ z : Fin 3 → ℤ, Even (∑ i, z i) ∧ x = (Real.sqrt 2)⁻¹ • grid z}

def separated (α : ℝ) (X : Finset Point) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 - α < dist x y

def contacts (α : ℝ) (X : Finset Point) (x : Point) : Finset Point :=
  X.filter fun y => y ≠ x ∧ dist x y ≤ 1 + α

def deficient (α : ℝ) (X : Finset Point) : Finset Point :=
  X.filter fun x => (contacts α X x).card < 12

def good (α L : ℝ) (X : Finset Point) : Finset Point :=
  X.filter fun x => ∀ y ∈ deficient α X, L < dist x y

def hexType (α : ℝ) (X : Finset Point) (x : Point) : ℝ :=
  let S := contacts α X x
  if S.card = 12 ∧ (S.offDiag.filter fun e => 1.96 < dist e.1 e.2).card = 6 then 1 else 0

def missing (α : ℝ) (X : Finset Point) : ℝ :=
  ∑ x ∈ X, (12 - ((contacts α X x).card : ℝ))

def strain (α : ℝ) (X : Finset Point) : ℝ :=
  (∑ x ∈ X, ∑ y ∈ contacts α X x, (dist x y - 1) ^ 2) / 2

def hexCount (α L : ℝ) (X : Finset Point) : ℝ :=
  ∑ x ∈ good α L X, hexType α X x

def energy (V : ℝ → ℝ) (X : Finset Point) : ℝ :=
  (∑ e ∈ X.offDiag, V (dist e.1 e.2)) / 2

abbrev Vec := {x : Point // x ∈ lattice ∧ x ≠ 0}

def bulk (V : ℝ → ℝ) : ℝ := (∑' v : Vec, V ‖v.val‖) / 2

def bad (α L : ℝ) (X : Finset Point) : Finset Point :=
  X.filter fun x => x ∉ good α L X ∨ hexType α X x = 1

def chartRadius (α L : ℝ) (X : Finset Point) (x : Point) : ℝ :=
  Metric.infDist x (bad α L X : Set Point) / 10000

def collar (α L : ℝ) (X : Finset Point) : Finset Point :=
  X.filter fun x => chartRadius α L X x < 2

end Fcc
