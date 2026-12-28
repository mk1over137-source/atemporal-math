module

public import FccMeshData
public import FccOscillation
public import FccTraceEdge

/-!
Analytic inputs to P20 and P27 in the continuous piecewise affine case.
Both are propositions. The scale is explicit. The norm is the operator norm.
-/

@[expose] public section

open Metric MeasureTheory Finset
open scoped Classical

namespace Fcc

/-- The deformation is continuous on the ball and agrees with affine maps
on finitely many closed polytopes covering it. -/
def finitePieces (a : Point) (t : ℝ) (u : Point → Point) : Prop :=
  ContinuousOn u (ball a t) ∧ ∃ I : Finset (Finset Point),
    (∀ S ∈ I, affinePiece u S) ∧
      ∀ z ∈ ball a t, ∃ S ∈ I, z ∈ convexHull ℝ (S : Set Point)

/-- Ball case of Friesecke, James and Müller, Theorem 3.1, squared, with an
integrable majorant for the pointwise squared distance to proper rotations. -/
def geometricRigidity : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ (a : Point) (t : ℝ) (u : Point → Point) (g : Point → ℝ),
    0 < t → finitePieces a t u → IntegrableOn g (ball a t) →
    (∀ᵐ z ∂volume.restrict (ball a t), ∃ S : OrthogonalMap, isRotation S ∧ gradCost S u z ≤ g z) →
    ∃ R : OrthogonalMap, isRotation R ∧ IntegrableOn (gradCost R u) (ball a t) ∧
      (∫ z in ball a t, gradCost R u z) ≤ K * ∫ z in ball a t, g z

/-- Ball Poincaré inequality for the residual field after subtracting an
arbitrary rotation. The centred linear map has zero mean. -/
def ballPoincare : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ (a : Point) (t : ℝ) (u : Point → Point) (R : OrthogonalMap),
    0 < t → finitePieces a t u → IntegrableOn (gradCost R u) (ball a t) →
    let f := fun z => ‖u z - meanAt u a t - R (z - a)‖ ^ 2
    IntegrableOn u (ball a t) ∧ IntegrableOn f (ball a t) ∧
      (∫ z in ball a t, f z) ≤ K * t ^ 2 * ∫ z in ball a t, gradCost R u z

/-- Finiteness of the polyhedral cover uses the actual construction domain. -/
theorem piecesOnBall {α T C : ℝ} {X : Finset Point} {u : Point → Point}
    (h : construction α T C X u) {a : Point} {t : ℝ}
    (hs : ball a t ⊆ ball 0 (6 * T)) : finitePieces a t u := by
  obtain ⟨I, hi, hI⟩ := finiteMeshCover (6 * T)
  refine ⟨h.2.2.1.mono hs, I.filter (affinePiece u), fun _ h' => (mem_filter.mp h').2, ?_⟩
  intro z hz
  obtain ⟨S, hm, hh⟩ := hI z (ball_subset_closedBall (hs hz))
  exact ⟨S, mem_filter.mpr ⟨hm, (constructionPiece h (hi _ hm) (hs hz) hh).1⟩, hh⟩

end Fcc
