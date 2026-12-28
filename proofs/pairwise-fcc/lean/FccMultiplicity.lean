module

public import FccCollar

/-! P30. Every physical edge in the strain is counted at most cubically many times. -/

public section

open scoped Classical

namespace Fcc

/-- Squared strain is nonnegative, with no separation assumption. -/
theorem strain_nonneg (α : ℝ) (X : Finset Point) : 0 ≤ strain α X := by
  unfold strain
  positivity

/-- Bound the weighted multiplicity by counting the centres within range of
just the first endpoint. No disjointness of the patches is required. -/
private theorem weightedBalls {X : Finset Point} {r K : ℝ}
    (hb : ∀ y ∈ X, ((X.filter fun x => dist x y ≤ r).card : ℝ) ≤ K)
    (f : Point → ℝ) (hf : ∀ y ∈ X, 0 ≤ f y) :
    (∑ x ∈ X, ∑ y ∈ X.filter (fun y => dist y x ≤ r), f y) ≤ K * ∑ y ∈ X, f y := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  simp_rw [dist_comm y, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hb y hy) (hf y hy)

private theorem localOnce (X : Finset Point) (α r : ℝ) (x : Point) :
    localStrain α r X x ≤ (∑ y ∈ X.filter (fun y => dist y x ≤ 8 * r),
      ∑ z ∈ contacts α X y, (dist y z - 1) ^ 2) / 2 := by
  unfold localStrain strain
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)

/-- P30. The multiplicity factor for the local quadratic cost is uniform in all
sites and the displacement direction. -/
theorem localStrainSum :
    ∃ D : ℝ, 0 < D ∧ ∀ X : Finset Point, spaced X → ∀ α r : ℝ, 1 ≤ r →
      (∑ x ∈ X, localStrain α r X x) ≤ D * r ^ 3 * strain α X := by
  obtain ⟨K, hK, hk⟩ := sitesNearSet
  refine ⟨K * 9 ^ 3, by positivity, ?_⟩
  intro X hs α r hr
  have hb (y : Point) (_ : y ∈ X) :
      ((X.filter fun x => dist x y ≤ 8 * r).card : ℝ) ≤ K * 9 ^ 3 * r ^ 3 := by
    have h := hk X hs {y} _ (8 * r) (by linarith) (Finset.filter_subset _ X)
      (fun x hx => ⟨y, Finset.mem_singleton_self y, (Finset.mem_filter.mp hx).2⟩)
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at h
    rw [mul_assoc, ← mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) _) hK.le)
  refine (Finset.sum_le_sum (s := X) (fun x _ => localOnce X α r x)).trans ?_
  unfold strain
  rw [← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (weightedBalls hb _ (by intros; positivity)) (by norm_num)

end Fcc
