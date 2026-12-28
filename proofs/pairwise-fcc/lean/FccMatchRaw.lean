module

public import FccCharts

/-! P09 and P11. The matching data before and after the local quantitative estimate. -/

@[expose] public section

namespace Fcc

/-- The two-sided rooted matching at tolerance ε, before identifying any contacts. -/
def rawPatch (ε : ℝ) (X : Finset Point) (x : Point) (σ : ℤ → Fin 3) (P : Finset Point)
    (u : Point → Point) (A : OrthogonalMap) : Prop :=
  stacking σ ∧ u 0 = x ∧ Set.InjOn u P ∧
    barlow σ ∩ Metric.closedBall 0 12 ⊆ P ∧
    (P : Set Point) ⊆ barlow σ ∩ Metric.closedBall 0 13 ∧
    (X : Set Point) ∩ Metric.closedBall x 12 ⊆ u '' P ∧
    u '' P ⊆ (X : Set Point) ∩ Metric.closedBall x 13 ∧
    ∀ z ∈ P, dist (u z) (x + A z) ≤ ε

/-- P09. Uniform two-sided matching at all sites far enough from deficient sites. -/
def rawPatchClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L a : ℝ, 16 < L ∧ 0 < a ∧
    ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, separated α X →
    ∀ x ∈ good α L X, ∃ σ P u A, rawPatch ε X x σ P u A

/-- P11. Once stars match, one rigid frame gives an order α estimate near the root. -/
def upgradeClaim : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → ∀ X x σ P u A, separated α X → rawPatch ε X x σ P u A →
    (∀ z ∈ P, ‖z‖ ≤ 9 → Set.BijOn u (star (barlow σ) z) (contacts α X (u z))) →
    ∃ R : OrthogonalMap, ∀ z ∈ P, ‖z‖ ≤ 5 → dist (u z) (x + R z) ≤ C * α

end Fcc
