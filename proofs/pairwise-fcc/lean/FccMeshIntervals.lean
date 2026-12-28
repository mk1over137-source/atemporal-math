module

public import FccChordUniform
public import FccSegmentCover

/-! P24. Clip a finite family of simplices to the closed reference bond.
A nonempty clipped set is a closed interval, possibly a singleton. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Fcc

/-- Arclength parameters at which the segment visits a closed simplex. -/
def visit (v : Point) (S : Finset Point) : Set ℝ :=
  Set.Icc 0 ‖v‖ ∩ along v ⁻¹' convexHull ℝ (S : Set Point)

private theorem visitInterval (v : Point) (S : Finset Point) (h : (visit v S).Nonempty) :
    visit v S = Set.Icc (sInf (visit v S)) (sSup (visit v S)) := by
  let f := LinearMap.toSpanSingleton ℝ Point (‖v‖⁻¹ • v)
  have hf : along v = ⇑f := by
    funext s
    rw [along, div_eq_mul_inv, mul_smul]
    rfl
  have hv : Convex ℝ (visit v S) := by
    rw [visit, hf]
    exact (convex_Icc _ _).inter ((convex_convexHull _ _).linear_preimage f)
  apply eq_Icc_of_connected_compact (hv.isConnected h)
  rw [visit, hf]
  exact isCompact_Icc.inter_right
    ((S.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage f.continuous_of_finiteDimensional)

theorem segmentFraction {v : Point} (hv : 0 < ‖v‖) {s : ℝ} (hs : s ∈ Set.Icc 0 ‖v‖) :
    s / ‖v‖ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hs.1 hv.le, (div_le_one hv).mpr hs.2⟩

private theorem visitedVertex {v : Point} (hv : 0 < ‖v‖) {S : Finset Point} (hc : meshSimplex S)
    (hi : (visit v S).Nonempty) {x : Point} (hx : x ∈ S) : ‖x‖ ≤ 1 + ‖v‖ := by
  obtain ⟨s, hs, hm⟩ := hi
  have ht : dist (along v s) x ≤ 1 := by
    apply convexHull_min _ (convex_closedBall x 1) hm
    exact fun _ hy => meshDiameter hc hy hx
  have hu : ‖along v s‖ = s := by
    rw [along, norm_smul, Real.norm_eq_abs, abs_of_nonneg (segmentFraction hv hs).1,
      div_mul_cancel₀ _ hv.ne']
  rw [dist_comm] at ht
  exact (norm_le_norm_sub_add x (along v s)).trans (add_le_add
    (by rwa [← dist_eq_norm]) (hu.le.trans hs.2))

/-- A finite closed interval cover indexed by actual simplices visited by the segment. -/
theorem meshVisits {v : Point} (hv : 0 < ‖v‖) :
    ∃ (I : Finset (Finset Point)) (a b : Finset Point → ℝ),
      (∀ s ∈ Set.Icc 0 ‖v‖, ∃ S ∈ I, s ∈ Set.Icc (a S) (b S)) ∧
      ∀ S ∈ I, meshSimplex S ∧ (visit v S).Nonempty ∧
        visit v S = Set.Icc (a S) (b S) := by
  let F := gridFinite (1 + ‖v‖) (by positivity)
  let I := F.toFinset.powerset.filter fun S => meshSimplex S ∧ (visit v S).Nonempty
  refine ⟨I, fun S => sInf (visit v S), fun S => sSup (visit v S), ?_, ?_⟩
  · intro s hs
    obtain ⟨S, hc, hm⟩ := meshCover (along v s)
    have hi : (visit v S).Nonempty := ⟨s, hs, hm⟩
    refine ⟨S, mem_filter.mpr ⟨mem_powerset.mpr ?_, hc, hi⟩, ?_⟩
    · intro x hx
      exact F.mem_toFinset.mpr ⟨hc.2.1 hx, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact visitedVertex hv hc hi hx⟩
    rw [← visitInterval v S hi]
    exact ⟨hs, hm⟩
  intro S hS
  obtain ⟨hc, hi⟩ := (mem_filter.mp hS).2
  exact ⟨hc, hi, visitInterval v S hi⟩

end Fcc
