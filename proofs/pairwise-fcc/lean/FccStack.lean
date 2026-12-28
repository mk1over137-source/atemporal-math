module

public import FccSpec

/-! The stacking flux uses the sign convention of Goel, section 4.1, with H = 1 - f. -/

@[expose] public section

open scoped Classical

noncomputable section

namespace Fcc

/-- Neighbour values minus the central value, summed over all neighbours. -/
def flux (N : Point → Finset Point) (H : Point → ℝ) (x : Point) : ℝ :=
  ∑ y ∈ N x, (H y - H x)

/-- P15 algebra for a central layer of six and two adjacent triples. -/
def layerClaim : Prop :=
  ∀ (N : Point → Finset Point) (H : Point → ℝ) (x : Point) (a b : ℝ),
    (N x).card = 12 →
    (∑ y ∈ N x, H y) = 6 * H x + 3 * a + 3 * b →
    a + b = 2 * H x + flux N H x / 3

/-- P15 estimate of total stacking error using the excluded vertices. -/
def discrepancyClaim : Prop :=
  ∀ (X G : Finset Point) (N : Point → Finset Point) (H m : Point → ℝ),
    G ⊆ X → (∀ x ∈ X, N x ⊆ X) →
    (∀ x ∈ X, ∀ y ∈ X, y ∈ N x ↔ x ∈ N y) →
    (∀ x ∈ X \ G, (N x).card ≤ 12) →
    (∀ x ∈ X, H x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x ∈ G, m x = 2 * H x + flux N H x / 3) →
      |(∑ x ∈ G, m x) - 2 * ∑ x ∈ G, H x| ≤ 4 * ((X \ G).card : ℝ)

end Fcc
