module

public import FccMeshIntervals
public import FccFamilyProof

/-! P24–26. A common finite edge set for the clipped intervals, then integration
and lattice averaging using the previously proved implications. -/

public section

open Finset
open scoped Classical

namespace Fcc

private theorem localSegment {v : Point} (hv : 0 < ‖v‖) {K : ℝ} {S : Finset Point}
    (hc : chordBound K S) (hi : (visit v S).Nonempty) :
    ∃ (E : Finset Edge) (c : Edge → ℝ), (∀ e ∈ E, unitBond e ∧ nearSegment v e) ∧
      (∑ e ∈ E, |c e|) ≤ K ∧
      (∀ w s, s ∈ visit v S → ∀ t ∈ visit v S,
        inner ℝ v (meshMap w (along v s) - meshMap w (along v t)) / ‖v‖ =
          (s - t) * ∑ e ∈ E, c e * edgeForm w e) ∧
      ∀ e ∈ E, ∀ x ∈ e, ∀ s ∈ visit v S, dist x (along v s) ≤ Real.sqrt 2 := by
  let n := ‖v‖⁻¹ • v
  have hn : ‖n‖ = 1 := by
    dsimp only [n]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  obtain ⟨E, c, he, hm, hd⟩ := hc n hn
  refine ⟨E, c, ?_, hm, ?_, ?_⟩
  · obtain ⟨s, hs, hx⟩ := hi
    exact fun e h => ⟨(he e h).1, fun y hy =>
      ⟨s / ‖v‖, segmentFraction hv hs, (he e h).2 y hy _ hx⟩⟩
  · intro w s hs t ht
    have hh : along v s - along v t = (s - t) • n := by
      rw [along, along, ← sub_smul, ← sub_div, div_eq_mul_inv, mul_smul]
    rw [← hd w _ hs.2 _ ht.2 _ hh, real_inner_smul_left, div_eq_inv_mul]
  exact fun e h x hx s hs => (he e h).2 x hx _ hs.2

private theorem paddedSum {E F : Finset Edge} (h : F ⊆ E) (c : Edge → ℝ)
    (g : Edge → ℝ → ℝ) (hg : ∀ e, g e 0 = 0) :
    (∑ e ∈ E, g e (if e ∈ F then c e else 0)) = ∑ e ∈ F, g e (c e) := by
  rw [← sum_subset h (fun e _ he => by rw [ite_eq_right he, hg])]
  exact sum_congr rfl fun e he => by rw [ite_eq_left he]

/-- The full arclength partition including interpolation on every allowed cell,
one common bound for all segment lengths, and the endpoint residence bound. -/
theorem partitionProof : partitionClaim := by
  obtain ⟨K, hk, hc⟩ := uniformChord
  refine ⟨K, hk, ?_⟩
  intro v _ hr
  have hv := zero_lt_one.trans hr
  obtain ⟨I, a, b, hcover, hm⟩ := meshVisits hv
  have hl (S) (h : S ∈ I) := localSegment hv (hc S (hm S h).1) (hm S h).2.1
  choose! F c he hw hd ht using hl
  let E := I.biUnion F
  let d := fun S e => if e ∈ F S then c S e else 0
  have hu (e : Edge) (h : e ∈ E) : unitBond e ∧ nearSegment v e := by
    obtain ⟨S, hs, hf⟩ := mem_biUnion.mp h
    exact he S hs e hf
  obtain ⟨n, t, f, h⟩ := segmentedOfCover I a b d hcover hu meshInterpolation (by
    intro S hs
    have hf : F S ⊆ E := subset_biUnion_of_mem F hs
    rw [← (hm S hs).2.2]
    refine ⟨?_, ?_, ?_⟩
    · exact (paddedSum hf (c S) (fun _ r => |r|) (fun _ => abs_zero)).le.trans (hw S hs)
    · intro w s hs' t ht'
      rw [hd S hs w s hs' t ht']
      exact congrArg ((s - t) * ·)
        (paddedSum hf (c S) (fun e r => r * edgeForm w e) (fun _ => zero_mul _)).symm
    intro e _ hne
    exact ht S hs e (by
      by_contra hn
      exact hne (ite_eq_right hn)))
  exact ⟨n, t, E, f, meshMap, h⟩

/-- P26. Equivariant unit-bond reconstruction with linear absolute mass,
uniform individual bounds and support in the closed tube of radius √2. -/
theorem reconstructionProof : reconstructionClaim :=
  reconstructionOfPartition partitionProof

end Fcc
