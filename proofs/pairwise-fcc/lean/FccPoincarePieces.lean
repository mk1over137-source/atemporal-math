module

public import FccRigidInput
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! P20. A measurable upper bound on the slopes of every incident affine piece,
including at points where a whole line segment lies in a common face. -/

@[expose] public section

open Finset MeasureTheory Metric
open scoped RealInnerProductSpace

namespace Fcc

/-- A finite polytope cover with the difference formula on each closed piece and a common
pointwise upper bound for all squared operator norms there. -/
def slopeCover (U : Set Point) (f : Point → Point) (d : Point → ℝ) : Prop :=
  ∃ I : Finset (Finset Point), (∀ z ∈ U, ∃ S ∈ I, z ∈ convexHull ℝ (S : Set Point)) ∧
    ∀ S ∈ I, ∃ A : Point →L[ℝ] Point, ∀ z ∈ convexHull ℝ (S : Set Point),
      ‖A‖ ^ 2 ≤ d z ∧ ∀ w ∈ convexHull ℝ (S : Set Point), f w - f z = A (w - z)

/-- A common finite list of affine descriptions. Appending the empty face keeps the list
nonempty even when the ball is empty. -/
theorem finiteDescriptions {a : Point} {t : ℝ} {u : Point → Point} (h : finitePieces a t u) :
    ∃ (I : Finset (Finset Point)) (A : Finset Point → Point →ₗ[ℝ] Point)
      (b : Finset Point → Point), I.Nonempty ∧
      (∀ S ∈ I, ∀ z ∈ convexHull ℝ (S : Set Point), u z = b S + A S z) ∧
      ∀ z ∈ ball a t, ∃ S ∈ I, z ∈ convexHull ℝ (S : Set Point) := by
  classical
  obtain ⟨I, hi, hc⟩ := h.2
  have hp (S) (hs : S ∈ insert ∅ I) : affinePiece u S := by
    rcases mem_insert.mp hs with rfl | hs
    · exact ⟨0, 0, by simp⟩
    exact hi S hs
  unfold affinePiece at hp
  choose! A b ha using hp
  refine ⟨insert ∅ I, A, b, insert_nonempty _ _, ha, ?_⟩
  intro z hz
  obtain ⟨S, hs, hg⟩ := hc z hz
  exact ⟨S, mem_insert_of_mem hs, hg⟩

/-- Away from the frontiers of the polytopes, every piece containing the point gives its
actual derivative. -/
private theorem derivativeOnPieces {I : Finset (Finset Point)} {u : Point → Point}
    {A : Finset Point → Point →ₗ[ℝ] Point} {b : Finset Point → Point}
    (ha : ∀ S ∈ I, ∀ z ∈ convexHull ℝ (S : Set Point), u z = b S + A S z) :
    ∀ᵐ z ∂volume, ∀ S ∈ I, z ∈ convexHull ℝ (S : Set Point) →
      fderiv ℝ u z = (A S).toContinuousLinearMap := by
  have he : ∀ᵐ z ∂volume, ∀ i : I, z ∉ frontier (convexHull ℝ (i.val : Set Point)) := by
    refine ae_all_iff.mpr fun i => ?_
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact (convex_convexHull _ _).addHaar_frontier volume
  filter_upwards [he] with z hz S hs hg
  have hi : z ∈ interior (convexHull ℝ (S : Set Point)) :=
    by_contra fun hn => hz ⟨S, hs⟩ ⟨subset_closure hg, hn⟩
  refine (((A S).toContinuousLinearMap.hasFDerivAt.const_add (b S)).congr_of_eventuallyEq
    ?_).fderiv
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with w hw
  exact ha S hs w hw

/-- The maximum of squared slopes on the incident closed pieces agrees with the actual
cost almost everywhere, while controlling restrictions on every segment. -/
theorem slopeData {a : Point} {t : ℝ} {u : Point → Point} (h : finitePieces a t u)
    (R : OrthogonalMap) :
    ∃ (d : Point → ℝ) (M : ℝ), Measurable d ∧ (∀ z, 0 ≤ d z) ∧ (∀ z, d z ≤ M) ∧
      d =ᵐ[volume.restrict (ball a t)] gradCost R u ∧
      slopeCover (ball a t) (fun z => u z - R (z - a)) d := by
  obtain ⟨I, A, b, hI, ha, hc⟩ := finiteDescriptions h
  let D (S) := (A S).toContinuousLinearMap - R.toContinuousLinearEquiv.toContinuousLinearMap
  let q (S : Finset Point) := (convexHull ℝ (S : Set Point)).indicator fun _ => ‖D S‖ ^ 2
  let d := I.sup' hI q
  let M := I.sup' hI (fun S => ‖D S‖ ^ 2)
  have hd (S) (hs : S ∈ I) (z) (hz : z ∈ convexHull ℝ (S : Set Point)) :
      ‖D S‖ ^ 2 ≤ d z := by
    exact (Set.indicator_of_mem hz (fun _ => ‖D S‖ ^ 2)).symm.le.trans (le_sup' q hs z)
  refine ⟨d, M, measurable_sup' hI ?_, ?_, ?_, ?_, I, hc, ?_⟩
  · exact fun S _ => measurable_const.indicator (S.finite_toSet.isClosed_convexHull ℝ).measurableSet
  · intro z
    exact (Set.indicator_nonneg (fun _ _ => sq_nonneg _) z).trans (le_sup' q hI.choose_spec z)
  · intro z
    unfold d
    rw [Finset.sup'_apply]
    refine sup'_le hI _ fun S hs => le_trans ?_ (le_sup' (fun W => ‖D W‖ ^ 2) hs)
    by_cases hz : z ∈ convexHull ℝ (S : Set Point)
    · exact (Set.indicator_of_mem hz _).le
    exact (Set.indicator_of_notMem hz _).le.trans (sq_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (derivativeOnPieces ha)] with z hz he
    have hD (S) (hs : S ∈ I) (hg : z ∈ convexHull ℝ (S : Set Point)) :
        gradCost R u z = ‖D S‖ ^ 2 := by rw [gradCost, he S hs hg]
    obtain ⟨T, ht', hg⟩ := hc z hz
    refine le_antisymm ?_ ((hD T ht' hg).le.trans (hd T ht' z hg))
    unfold d
    rw [Finset.sup'_apply]
    refine sup'_le hI _ fun S hs => ?_
    by_cases hy : z ∈ convexHull ℝ (S : Set Point)
    · rw [hD S hs hy]
      exact (Set.indicator_of_mem hy _).le
    exact (Set.indicator_of_notMem hy _).le.trans (sq_nonneg _)
  intro S hs
  refine ⟨D S, fun z hz => ⟨hd S hs z hz, ?_⟩⟩
  intro w hw
  dsimp only
  rw [ha S hs w hw, ha S hs z hz, sub_sub_sub_comm, add_sub_add_left_eq_sub, ← map_sub,
    ← map_sub, sub_sub_sub_cancel_right]
  rfl

end Fcc
