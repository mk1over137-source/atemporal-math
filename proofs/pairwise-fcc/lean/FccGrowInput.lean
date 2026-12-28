module

public import FccMatchRaw

/-! P11. Propagation across triangular faces in the inner Barlow patch. -/

@[expose] public section

namespace Fcc

/-- A known unit triangle of the packing incident to a site. -/
def seeded (σ : ℤ → Fin 3) (J : Set Point) (z : Point) : Prop :=
  z ∈ J ∧ ∃ y ∈ star (barlow σ) z, y ∈ J ∧ ∃ w ∈ star (barlow σ) z,
    w ∈ J ∧ dist y w = 1

/-- A known unit triangle determines all vertices of every incident cell
contained in the matched region. -/
def growClosed (σ : ℤ → Fin 3) (J : Set Point) : Prop :=
  ∀ F : Finset Point, unitCell F → (F : Set Point) ⊆ barlow σ ∩ Metric.closedBall 0 9 →
    (∃ z ∈ F, ∃ y ∈ F, ∃ w ∈ F, z ∈ J ∧ y ∈ J ∧ w ∈ J ∧
      dist y z = 1 ∧ dist w z = 1 ∧ dist y w = 1) → (F : Set Point) ⊆ J

end Fcc
