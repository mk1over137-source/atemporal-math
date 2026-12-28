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

/-- Real Euclidean three-space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Embed integer triples into the physical coordinate system. -/
def grid (z : Fin 3 → ℤ) : Point := WithLp.toLp 2 fun i => (z i : ℝ)

/-- The even coordinate-sum lattice scaled to nearest-neighbour distance one. -/
def lattice : Set Point :=
  {x | ∃ z : Fin 3 → ℤ, Even (∑ i, z i) ∧ x = (Real.sqrt 2)⁻¹ • grid z}

/-- Every two distinct atoms are strictly outside the repulsive core. -/
def separated (α : ℝ) (X : Finset Point) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 - α < dist x y

/-- Other atoms within the upper cutoff around x. -/
def contacts (α : ℝ) (X : Finset Point) (x : Point) : Finset Point :=
  X.filter fun y => y ≠ x ∧ dist x y ≤ 1 + α

/-- Atoms having fewer than twelve contacts. -/
def deficient (α : ℝ) (X : Finset Point) : Finset Point :=
  X.filter fun x => (contacts α X x).card < 12

/-- Atoms at distance strictly greater than L from every deficient atom. -/
def good (α L : ℝ) (X : Finset Point) : Finset Point :=
  X.filter fun x => ∀ y ∈ deficient α X, L < dist x y

/-- Indicator of twelve contacts and six ordered far pairs among them. -/
def hexType (α : ℝ) (X : Finset Point) (x : Point) : ℝ :=
  let S := contacts α X x
  if S.card = 12 ∧ (S.offDiag.filter fun e => 1.96 < dist e.1 e.2).card = 6 then 1 else 0

/-- Total signed deficit relative to twelve contacts per atom. -/
def missing (α : ℝ) (X : Finset Point) : ℝ :=
  ∑ x ∈ X, (12 - ((contacts α X x).card : ℝ))

/-- Sum of squared length errors on unordered contacts. -/
def strain (α : ℝ) (X : Finset Point) : ℝ :=
  (∑ x ∈ X, ∑ y ∈ contacts α X x, (dist x y - 1) ^ 2) / 2

/-- Number of good sites of hexagonal type, as a real number. -/
def hexCount (α L : ℝ) (X : Finset Point) : ℝ :=
  ∑ x ∈ good α L X, hexType α X x

/-- Finite pair energy, counting each unordered pair once. -/
def energy (V : ℝ → ℝ) (X : Finset Point) : ℝ :=
  (∑ e ∈ X.offDiag, V (dist e.1 e.2)) / 2

/-- Nonzero vectors of the scaled FCC lattice. -/
abbrev Vec := {x : Point // x ∈ lattice ∧ x ≠ 0}

/-- Half the lattice sum at the origin. Convergence is a separate assertion. -/
def bulk (V : ℝ → ℝ) : ℝ := (∑' v : Vec, V ‖v.val‖) / 2

/-- Sites outside the good set together with all hexagonal sites. -/
def bad (α L : ℝ) (X : Finset Point) : Finset Point :=
  X.filter fun x => x ∉ good α L X ∨ hexType α X x = 1

/-- Depth divided by 10000, with infDist zero for an empty bad set. -/
def chartRadius (α L : ℝ) (X : Finset Point) (x : Point) : ℝ :=
  Metric.infDist x (bad α L X : Set Point) / 10000

/-- Centres whose available chart radius is below two. -/
def collar (α L : ℝ) (X : Finset Point) : Finset Point :=
  X.filter fun x => chartRadius α L X x < 2

end Fcc
