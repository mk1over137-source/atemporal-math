module

public import FccEstimates

/-! A fixed mesh for the surface inequality. Count only points lying within half the
separation scale of a nondeficient site. Each projected pair needs two distinct witnesses. -/

@[expose] public section

noncomputable section
namespace Fcc
open scoped Classical

/-- Integer indices of the half-open cube with side one hundredth containing a point. -/
def gridIndex (p : Point) : Fin 3 → ℤ := fun i => ⌊100 * p i⌋

/-- Cubes meeting the union of the open half-separation balls at nondeficient sites. -/
def gridCloud (α : ℝ) (X : Finset Point) : Set (Fin 3 → ℤ) :=
  gridIndex '' (⋃ x ∈ X \ deficient α X, Metric.ball x ((1-α)/2))

/-- A site whose two projected indices differ from the given pair by at most 100. -/
def gridWitness (D : Finset Point) (i j : Fin 3) (a b : ℤ) (z : Point) : Prop :=
  z ∈ D ∧ |gridIndex z i - a| ≤ 100 ∧ |gridIndex z j - b| ≤ 100

end Fcc

