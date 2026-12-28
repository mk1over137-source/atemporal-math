module

public import FccBall
public import FccTotalLoss

/-! P36. Exhaust the lattice through whole shells even though the active cutoffs vary. -/

public section

open Filter
open scoped Classical Topology

namespace Fcc

private theorem finiteVec (T : ℝ) : {v : Vec | ‖v.val‖ ≤ T}.Finite := by
  have h := (ballCut_finite T).preimage (Subtype.val_injective
    (p := fun v => v ∈ lattice ∧ v ≠ 0)).injOn
  exact h.subset fun v hv => ⟨v.property.1, by rwa [Metric.mem_closedBall, dist_zero_right]⟩

private noncomputable def vecs (T : ℝ) := (finiteVec T).toFinset

private theorem mem_vecs (T : ℝ) (v : Vec) : v ∈ vecs T ↔ ‖v.val‖ ≤ T :=
  (finiteVec T).mem_toFinset

/-- Complete nonunit shells through the specified real cutoff. -/
noncomputable def shellsTo (T : ℝ) : Finset Point :=
  ((vecs T).filter fun v => 1 < ‖v.val‖).image Subtype.val

/-- These shells include every eligible site, including all ties at T. -/
theorem shellsTo_spec (T : ℝ) :
    (shellsTo T : Set Point) = {v ∈ lattice | 1 < ‖v‖ ∧ ‖v‖ ≤ T} := by
  ext v
  simp only [shellsTo, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, mem_vecs,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, ⟨ht, h⟩, rfl⟩
    exact ⟨v.property.1, h, ht⟩
  · rintro ⟨hv, h, ht⟩
    have hne : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
    exact ⟨⟨v, hv, hne⟩, ⟨ht, h⟩, rfl⟩

/-- The reference slope sum converges along complete real-radius truncations. -/
theorem slope_limit {V : ℝ → ℝ}
    (h : HasSum (fun v : Vec => if 1 < ‖v.val‖ then ‖v.val‖ * deriv V ‖v.val‖ / 6 else 0)
      (-2 * deriv V 1)) :
    Tendsto (fun T => ∑ v ∈ shellsTo T, ‖v‖ * deriv V ‖v‖ / 6) atTop (𝓝 (-2 * deriv V 1)) := by
  have ht : Tendsto vecs atTop atTop := by
    refine tendsto_atTop_finset_of_monotone ?_ ?_
    · intro a b hab v hv
      exact (mem_vecs b v).mpr (((mem_vecs a v).mp hv).trans hab)
    · intro v
      exact ⟨_, (mem_vecs ‖v.val‖ v).mpr le_rfl⟩
  have h' : Tendsto (fun S : Finset Vec =>
      ∑ v ∈ S, if 1 < ‖v.val‖ then ‖v.val‖ * deriv V ‖v.val‖ / 6 else 0)
      atTop (𝓝 (-2 * deriv V 1)) := h
  refine (h'.comp ht).congr' (Eventually.of_forall fun T => ?_)
  simp only [Function.comp_apply, shellsTo, Finset.sum_image Subtype.val_injective.injOn,
    Finset.sum_filter]

/-- Once the cutoff dominates the largest active radius, all retained rows fit. -/
theorem eventually_retained (α L : ℝ) (X : Finset Point) :
    ∀ᶠ T in atTop, ∀ x ∈ X, ∀ v ∈ lattice, retained α L X x v → v ∈ shellsTo T := by
  obtain ⟨M, hM⟩ := (X.finite_toSet.image (chartRadius α L X)).bddAbove
  filter_upwards [eventually_ge_atTop M] with T hT x hx v hv hr
  exact (Set.ext_iff.mp (shellsTo_spec T) v).mpr
    ⟨hv, hr.2.1, hr.2.2.trans ((hM ⟨x, hx, rfl⟩).trans hT)⟩

end Fcc
