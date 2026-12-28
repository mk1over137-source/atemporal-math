module

public import FccRootSum

/-! P32. Compare active radii on a whole shell near a deep contact. -/

public section

open scoped Classical

namespace Fcc

/-- Any nonzero incoming shell sum has its root in the reference chart. -/
theorem actualRootNear {B r α L : ℝ} {E : Point → Finset Edge} {c : Point → Edge → ℝ}
    {X : Finset Point} {x y d : Point} {u w : Point → Point} (hf : family B E c)
    (hb : B * α ≤ 1 / 10) (hr : 1 < r)
    (S : Finset Point) (hS : (S : Set Point) = {v ∈ lattice | ‖v‖ = r})
    {U : ℝ} (hU : 40 * r ≤ U) (hc : chart α U B X y w)
    (hx : x ∈ X) (hu : 2 ≤ chartRadius α L X x →
      chart α (40 * chartRadius α L X x) B X x u)
    (hne : (∑ v ∈ S, if retained α L X x v then emitted E c u v s(y, d) else 0) ≠ 0) :
    ∃ z ∈ lattice, ‖z‖ ≤ 6 * r ∧ w z = x := by
  obtain ⟨v, hv, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hl, hv'⟩ := (Set.ext_iff.mp hS v).mp hv
  have ht : retained α L X x v := by_contra fun hn => h (ite_eq_right hn)
  rw [ite_eq_left ht] at h
  obtain ⟨e, he, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : Sym2.map u e = s(y, d) := by_contra fun hn' => hn (ite_eq_right hn')
  obtain ⟨p, hp, hyp⟩ := Sym2.mem_map.mp (show y ∈ Sym2.map u e by simp [heq])
  have hd := nearSegment_norm ht.2.1.le ((hf v hl ht.2.1).1 e he).2.1 hp
  have hm := (abs_le.mp (chartRadiusError (hu ht.1)
    (v := p) (by linarith [ht.2.2]))).2
  rw [hyp, dist_comm] at hm
  have hxy : dist x y ≤ 4 * r := by
    linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg p)]
  obtain ⟨z, ⟨hz, ht'⟩, hz'⟩ := hc.2.2.2.2.2.2
    (show x ∈ (X : Set Point) ∩ Metric.closedBall y (U / 4) from
      ⟨hx, Metric.mem_closedBall.mpr (by linarith)⟩)
  have hdist := (abs_le.mp (chartRadiusError hc (v := z) (by simpa using ht'))).1
  rw [hz'] at hdist
  exact ⟨z, hz, by linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg z)], hz'⟩

/-- The infimum is taken over a nonempty bad set. -/
theorem radius_lower {x : Point} {X : Finset Point} {α L t : ℝ}
    (hne : (bad α L X).Nonempty) (h : ∀ y ∈ bad α L X, 10000 * t ≤ dist x y) :
    t ≤ chartRadius α L X x := by
  unfold chartRadius
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact (Metric.le_infDist (Finset.coe_nonempty.mpr hne)).mpr fun _ hy => h _ hy

end Fcc
