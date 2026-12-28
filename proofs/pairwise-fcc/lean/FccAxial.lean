module

public import FccGrid
public import FccBond

/-! An axial long bond. The domain is a finite set of distinct unoriented edges. -/

@[expose] public section

open scoped Classical
noncomputable section

namespace Fcc

/-- The nth lattice site in the positive first coordinate direction. -/
def axialSite (n : ℕ) : Point := meshPoint ![2 * (n : ℤ), 0, 0]

/-- The mass and the joint mass and peak inequalities hold without restricting support. -/
def axialLower : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (E : Finset Edge) (c : Edge → ℝ) (B : ℝ),
    0 ≤ B → (∀ e ∈ E, unitBond e ∧ |c e| ≤ B) → represents (axialSite n) E c →
    3 * ‖axialSite n‖ ≤ ∑ e ∈ E, |c e| ∧
    3 * ‖axialSite n‖ + 2 * Real.sqrt 2 ≤ (∑ e ∈ E, |c e|) + 8 * B

/-- Attainment within the tube of radius one over the square root of two. -/
def axialUpper : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (E : Finset Edge) (c : Edge → ℝ),
    (∀ e ∈ E, unitBond e ∧ |c e| ≤ Real.sqrt 2 / 4 ∧
      ∀ x ∈ e, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        dist x (t • axialSite n) ≤ (Real.sqrt 2)⁻¹) ∧
    represents (axialSite n) E c ∧ (∑ e ∈ E, |c e|) = 3 * ‖axialSite n‖

end Fcc
