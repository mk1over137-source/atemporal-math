module

public import FccCharts
import FccTransport

/-! P19. Lifts of lattice vertices carry a coherent frame and control every cell. -/

@[expose] public section

open Finset Metric
open scoped Classical

namespace Fcc

/-- Site and frame control before interpolation and the proof of injectivity. -/
def siteLift (α T C : ℝ) (X : Finset Point) (U : Point → FramedSite) : Prop :=
  let P := latticePatch (6 * T + 2)
  ∀ z ∈ P, (U z).1 ∈ X ∧ isRotation (U z).2 ∧
    ∀ y ∈ star lattice z ∩ P, (U y).1 ∈ contacts α X (U z).1 ∧
      dist (U y).1 ((U z).1 + (U z).2 (y - z)) ≤ C * α ∧
      frameGap (U z).2 (U y).2 ≤ C * α

/-- The proper orbit contains the chosen frame. -/
theorem orbit_self (R : OrthogonalMap) : R ∈ orbit R := by
  refine ⟨LinearIsometryEquiv.refl ℝ Point, LinearMap.det_id, ?_, rfl⟩
  exact Set.image_id _

/-- Products of rotations are rotations. -/
theorem rotation_trans {A B : OrthogonalMap} (ha : isRotation A) (hb : isRotation B) :
    isRotation (A.trans B) := by
  change LinearMap.det (B.toLinearEquiv.toLinearMap ∘ₗ A.toLinearEquiv.toLinearMap) = 1
  unfold isRotation at ha hb
  rw [LinearMap.det_comp, ha, hb, one_mul]

/-- A proper cubic change of a proper frame remains proper. -/
theorem orbit_rotation {R S : OrthogonalMap} (h : isRotation R) (hs : S ∈ orbit R) :
    isRotation S := by
  obtain ⟨g, hg, -, rfl⟩ := hs
  exact rotation_trans hg h

/-- Any two distinct cell vertices are adjacent or have a shared neighbour. -/
theorem cell_steps {F : Finset Point} (hf : unitCell F) {x y : Point}
    (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) :
    dist y x = 1 ∨ ∃ z ∈ F, dist z x = 1 ∧ dist y z = 1 := by
  rcases hf with ht | ho
  · exact Or.inl (ht.2 y hy x hx hne.symm)
  obtain ⟨a, -, -, h₁⟩ := ho.2 x hx
  obtain ⟨b, -, -, h₂⟩ := ho.2 y hy
  have hc : ({x, a, y, b} : Finset Point).card < F.card := by
    rw [ho.1]
    exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right card_le_three 1).trans_lt
      (by decide))
  obtain ⟨z, hz, h⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_insert, mem_singleton, not_or] at h
  exact Or.inr ⟨z, hz, (dist_comm _ _).trans (h₁ z hz h.1 h.2.1), h₂ z hz h.2.2.1 h.2.2.2⟩

/-- Cellwise motion from transported labels, without using injectivity. -/
theorem siteMotion {α T C : ℝ} {X : Finset Point} {U : Point → FramedSite}
    (h : siteLift α T C X U) (hc : 0 ≤ C * α) {F : Finset Point} (hf : unitCell F)
    (hs : (F : Set Point) ⊆ latticePatch (6 * T + 2)) :
    ∃ (R : OrthogonalMap) (b : Point), isRotation R ∧
      ∀ z ∈ F, dist (U z).1 (b + R z) ≤ 3 * C * α := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < F.card by
    rcases hf with ht | ho
    · rw [ht.1]; decide
    rw [ho.1]; decide)
  obtain ⟨-, hR, he⟩ := h x (hs hx)
  refine ⟨(U x).2, (U x).1 - (U x).2 x, hR, ?_⟩
  intro y hy
  rw [show (U x).1 - (U x).2 x + (U x).2 y = (U x).1 + (U x).2 (y - x) by rw [map_sub]; abel]
  rcases eq_or_ne x y with rfl | hn
  · rw [sub_self, map_zero, add_zero, dist_self]; linarith
  rcases cell_steps hf hx hy hn with hd | ⟨z, hz, h₁, h₂⟩
  · exact (he y ⟨⟨(hs hy).1, hd⟩, hs hy⟩).2.1.trans (by linarith)
  obtain ⟨-, he₁, hg⟩ := he z ⟨⟨(hs hz).1, h₁⟩, hs hz⟩
  have he₂ := ((h z (hs hz)).2.2 y ⟨⟨(hs hy).1, h₂⟩, hs hy⟩).2.1
  have hu := frameGap_unit (U x).2 (U z).2 (v := y - z) ((dist_eq_norm y z).symm.trans h₂).le
  rw [dist_comm] at hu
  refine (dist_triangle _ _ _).trans ((add_le_add (d := C * α + C * α) he₂ ?_).trans ?_)
  · rw [show (U x).1 + (U x).2 (y - x) =
        (U x).1 + (U x).2 (z - x) + (U x).2 (y - z) by simp only [map_sub]; abel]
    exact (dist_add_add_le _ _ _ _).trans (add_le_add he₁ (hu.trans hg))
  · linarith

end Fcc
