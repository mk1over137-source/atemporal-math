module

public import FccEstimates

/-! P38. A point on the boundary supplies a new contact at any touching centre. -/

public section

namespace Fcc

/-- The finite union of closed unit balls is compact. -/
theorem isCompact_ballUnion (X : Finset Point) : IsCompact (ballUnion X) :=
  X.finite_toSet.isCompact_biUnion (fun x _ => isCompact_closedBall x 1)

/-- Every boundary point has distance one from the closest centres. -/
theorem frontier_ballUnion {X : Finset Point} {y : Point} (hy : y ∈ frontier (ballUnion X)) :
    (∃ x ∈ X, dist x y = 1) ∧ ∀ x ∈ X, 1 ≤ dist x y := by
  have hout (x : Point) (hx : x ∈ X) : 1 ≤ dist x y := by
    have hsub : Metric.ball x 1 ⊆ ballUnion X :=
      fun _ hz => Set.mem_iUnion₂.mpr ⟨x, hx, Metric.ball_subset_closedBall hz⟩
    rw [dist_comm, ← not_lt, ← Metric.mem_ball]
    exact fun h => hy.2 (interior_maximal hsub Metric.isOpen_ball h)
  have hin := frontier_subset_iff_isClosed.mpr (isCompact_ballUnion X).isClosed hy
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hin
  have hle : dist x y ≤ 1 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hxy
  exact ⟨⟨x, hx, hle.antisymm (hout x hx)⟩, hout⟩

private theorem deficient_of_exposed {α : ℝ} (hα : 0 < α)
    (hd : ∀ Z : Finset Point, separated α Z → ∀ x ∈ Z, (contacts α Z x).card ≤ 12)
    {X : Finset Point} (hX : separated α X) {y : Point} (hy : ∀ z ∈ X, 1 ≤ dist z y)
    {x : Point} (hx : x ∈ X) (hxy : dist x y = 1) : x ∈ deficient α X := by
  classical
  have hnew : y ∉ X := by
    intro h
    have he := hy y h
    rw [dist_self] at he
    exact one_pos.not_ge he
  have hsep : separated α (insert y X) := by
    intro z hz w hw hne
    rcases Finset.mem_insert.mp hz with hzy | hzX <;>
      rcases Finset.mem_insert.mp hw with hwy | hwX
    · exact (hne (hzy.trans hwy.symm)).elim
    · rw [hzy, dist_comm]
      exact (sub_lt_self _ hα).trans_le (hy w hwX)
    · rw [hwy]
      exact (sub_lt_self _ hα).trans_le (hy z hzX)
    · exact hX z hzX w hwX hne
  have hsub : contacts α X x ⊆ contacts α (insert y X) x := by
    intro z hz
    obtain ⟨hz', h⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz', h⟩
  have hlt : contacts α X x ⊂ contacts α (insert y X) x := by
    refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨y, ?_, fun h => hnew (Finset.mem_filter.mp h).1⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_, hxy.le.trans ?_⟩
    · exact fun he => hnew (he.symm ▸ hx)
    · exact le_add_of_nonneg_right hα.le
  exact Finset.mem_filter.mpr ⟨hx, (Finset.card_lt_card hlt).trans_le
    (hd _ hsep x (Finset.mem_insert_of_mem hx))⟩

/-- Conditional P38 exposure and nonempty deficiency from the stable degree bound. -/
theorem exposureOfDegree (hd : degreeClaim) : exposureClaim := by
  obtain ⟨a, ha, hdeg⟩ := hd
  refine ⟨a, ha, ?_⟩
  intro α hα hsmall X hne hX
  have bound (Z : Finset Point) (hz : separated α Z) (x : Point) (hx : x ∈ Z) :=
    ((hdeg α hα hsmall Z hz).1 x hx).1
  constructor
  · intro y hy
    obtain ⟨htouch, hout⟩ := frontier_ballUnion hy
    exact ⟨htouch, fun x hx => ⟨hout x hx, deficient_of_exposed hα bound hX hout hx⟩⟩
  · have hu : (ballUnion X).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_closedBall_self zero_le_one⟩⟩
    obtain ⟨y, hy⟩ := nonempty_frontier_iff.mpr ⟨hu, (isCompact_ballUnion X).ne_univ⟩
    obtain ⟨⟨x, hx, hxy⟩, hout⟩ := frontier_ballUnion hy
    exact ⟨x, deficient_of_exposed hα bound hX hout hx hxy⟩

end Fcc
