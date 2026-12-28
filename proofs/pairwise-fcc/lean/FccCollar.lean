module

public import FccPacking
public import FccExposure
public import FccCharts

/-! P10, P23, P33. Counting sites near a finite exceptional set. -/

public section

open scoped Classical

namespace Fcc

/-- Separated configurations in the small parameter range have the packing scale. -/
theorem spaced_of_separated {α : ℝ} {X : Finset Point} (hα : α < 1 / 10)
    (hs : separated α X) : spaced X := by
  intro x hx y hy hne
  linarith [hs x hx y hy hne]

/-- One universal bound handles any radius, any centres and any subset of their union. -/
theorem sitesNearSet :
    ∃ K : ℝ, 0 < K ∧ ∀ X : Finset Point, spaced X →
      ∀ (B Y : Finset Point) (r : ℝ), 0 ≤ r → Y ⊆ X →
      (∀ x ∈ Y, ∃ y ∈ B, dist x y ≤ r) →
      (Y.card : ℝ) ≤ K * (1 + r) ^ 3 * B.card := by
  obtain ⟨K, hK, hp⟩ := packingProof.1
  refine ⟨K, hK, ?_⟩
  intro X hs B Y r hr hY hnear
  let S := fun y => X.filter fun x => dist x y ≤ r
  have hu : Y ⊆ B.biUnion S := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hnear x hx
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hY hx, hxy⟩⟩
  have bound (y : Point) : ((S y).card : ℝ) ≤ K * (1 + r) ^ 3 := by
    obtain ⟨hf, h⟩ := hp X hs y r hr
    have ht : ↑(S y) ⊆ (X : Set Point) ∩ Metric.closedBall y r := by
      intro x hx
      exact Finset.mem_filter.mp hx
    rw [← Set.ncard_coe_finset]
    exact le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard ht hf)) h
  calc
    (Y.card : ℝ) ≤ ↑(∑ y ∈ B, (S y).card) :=
      Nat.cast_le.mpr ((Finset.card_le_card hu).trans Finset.card_biUnion_le)
    _ = ∑ y ∈ B, ((S y).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _y ∈ B, K * (1 + r) ^ 3 := Finset.sum_le_sum fun y _ => bound y
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Every deficient site is bad when the radius is nonnegative. -/
theorem deficient_subset_bad {α L : ℝ} (hL : 0 ≤ L) (X : Finset Point) :
    deficient α X ⊆ bad α L X := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, .inl ?_⟩
  intro hg
  have h := (Finset.mem_filter.mp hg).2 x hx
  rw [dist_self] at h
  exact h.not_ge hL

/-- An active centre has a buffer of radius ten thousand times its chart radius. -/
theorem depth_le_dist {α L : ℝ} {X : Finset Point} {y : Point}
    (hy : y ∈ bad α L X) (x : Point) : 10000 * chartRadius α L X x ≤ dist x y := by
  unfold chartRadius
  linarith [Metric.infDist_le_dist_of_mem (x := x) (s := ↑(bad α L X)) hy]

/-- The collar is covered even when the infimum is exactly a distance in the set. -/
theorem collarNear {α L : ℝ} {X : Finset Point} (h : (bad α L X).Nonempty)
    (x : Point) (hx : x ∈ collar α L X) : ∃ y ∈ bad α L X, dist x y ≤ 20000 := by
  have hr := (Finset.mem_filter.mp hx).2
  unfold chartRadius at hr
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff (x := x) (r := 20000)
    (Finset.coe_nonempty.mpr h)).mp (by linarith)
  exact ⟨y, hy, hxy.le⟩

end Fcc
