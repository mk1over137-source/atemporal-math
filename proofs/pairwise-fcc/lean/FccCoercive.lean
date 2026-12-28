module

public import FccEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! P37. Absorb the two energy errors at the radius supplied by P35 and P37. -/

public section

namespace Fcc

private theorem countBad (α L K : ℝ) (X : Finset Point)
    (hD : ((deficient α X).card : ℝ) ≤ missing α X)
    (hball : ∀ z : Point, (((X : Set Point) ∩ Metric.closedBall z L).ncard : ℝ) ≤ K) :
    0 ≤ hexCount α L X ∧ ((bad α L X).card : ℝ) ≤ K * missing α X + hexCount α L X := by
  classical
  let S := fun z => X.filter fun x => x ∈ Metric.closedBall z L
  have hs (z) : ((S z).card : ℝ) ≤ K := by
    rw [← Set.ncard_coe_finset, show (S z : Set Point) = ↑X ∩ Metric.closedBall z L by
      exact Finset.coe_filter _ _]
    exact hball z
  let H := (good α L X).filter fun x => hexType α X x = 1
  have hh : hexCount α L X = (H.card : ℝ) := by
    unfold H hexCount
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hexType]
  have subset : bad α L X ⊆ (deficient α X).biUnion S ∪ H := by
    intro x hx
    obtain ⟨hxX, ht⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_union.mpr ?_
    by_cases hg : x ∈ good α L X
    · exact Or.inr (Finset.mem_filter.mpr ⟨hg, ht.resolve_left (not_not.mpr hg)⟩)
    have hfar : ¬∀ z ∈ deficient α X, L < dist x z :=
      fun h => hg (Finset.mem_filter.mpr ⟨hxX, h⟩)
    push Not at hfar
    obtain ⟨z, hz, hd⟩ := hfar
    exact Or.inl (Finset.mem_biUnion.mpr
      ⟨z, hz, Finset.mem_filter.mpr ⟨hxX, Metric.mem_closedBall.mpr hd⟩⟩)
  have hu := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  have hb := hu.trans (Nat.add_le_add Finset.card_biUnion_le le_rfl)
  rw [hh]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  refine (Nat.cast_le.mpr hb).trans ?_
  rw [Nat.cast_add, Nat.cast_sum]
  refine add_le_add ?_ le_rfl
  refine (Finset.sum_le_card_nsmul _ _ K (fun z _ => hs z)).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hD ((Nat.cast_nonneg _).trans (hs 0))

private theorem smallErrors (κ C K : ℝ) (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → α < δ →
      min (1 / 2) κ ≤ 1 - C * α ^ ((1 : ℝ) / 4) - C * α * K ∧
      min (1 / 2) κ ≤ 2 * κ - C * α ^ ((1 : ℝ) / 4) ∧
      min (1 / 2) κ ≤ 2 - C * Real.sqrt α := by
  let err := fun α : ℝ => C * α ^ ((1 : ℝ) / 4)
  let F := fun α => min (1 - err α - C * α * K) (min (2 * κ - err α) (2 - C * Real.sqrt α))
  have hc : Continuous err := continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hF : Continuous F := by
    unfold F
    exact ((continuous_const.sub hc).sub ((continuous_const.mul continuous_id).mul
      continuous_const)).min ((continuous_const.sub hc).min
        (continuous_const.sub (continuous_const.mul Real.continuous_sqrt)))
  have h₀ : min (1 / 2) κ < F 0 := by
    simp only [F, err, Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0), mul_zero, zero_mul,
      sub_zero, Real.sqrt_zero]
    have h₁ := min_le_left ((1 : ℝ) / 2) κ
    have h₂ := min_le_right ((1 : ℝ) / 2) κ
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
    (hF.continuousAt.tendsto.eventually (lt_mem_nhds h₀))
  refine ⟨δ, hδ, fun α hα ha => ?_⟩
  have ht := (h (y := α) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hα])).le
  simpa only [F, err, le_min_iff] using ht

/-- The P37 estimate uses the same L for the collar, the energy and the hexagonal count.
The coercivity constant can be chosen as half the minimum of 1/2 and κ. -/
theorem coerciveOfAssembly (hp : packingClaim) (hd : degreeClaim) (ha : assemblyClaim) :
    coerciveClaim := by
  obtain ⟨L, hL, hmain⟩ := ha
  obtain ⟨B, _, hpack⟩ := hp.1
  obtain ⟨d, hd, hdegree⟩ := hd
  refine ⟨L, hL, ?_⟩
  intro κ hκ
  obtain ⟨a, C, ha, hC, henergy⟩ := hmain κ hκ
  let K := B * (1 + L) ^ 3
  obtain ⟨δ, hδ, hsmall⟩ := smallErrors κ C K hκ
  refine ⟨min a (min d δ), min (1 / 2) κ / 2, lt_min ha (lt_min hd hδ),
    div_pos (lt_min (by norm_num) hκ) (by norm_num), ?_⟩
  intro α hα ht V hV X hX hsep
  obtain ⟨ht', hten⟩ := lt_min_iff.mp ht
  obtain ⟨ha', hrest⟩ := lt_min_iff.mp ht'
  obtain ⟨hd', hδ'⟩ := lt_min_iff.mp hrest
  have hD := (hdegree α hα (lt_min hd' hten) X hsep).2
  have hspace : spaced X := by
    intro x hx y hy hxy
    exact (show 9 / 10 ≤ 1 - α by linarith).trans (hsep x hx y hy hxy).le
  obtain ⟨hh, hb⟩ := countBad α L K X hD
    (fun z => (hpack X hspace z L (by linarith)).2)
  have hE := (henergy α hα (lt_min ha' hten) V hV X hX hsep).2
  have hm : 0 ≤ missing α X := (Nat.cast_nonneg _).trans hD
  have hq : 0 ≤ strain α X := by unfold strain; positivity
  obtain ⟨hm', hq', hh'⟩ := hsmall α hα hδ'
  have hhex := mul_le_mul_of_nonneg_right hh' (mul_nonneg (Real.sqrt_nonneg α) hh)
  rw [sub_mul, ← mul_assoc (C * Real.sqrt α), mul_assoc C, ← sq, Real.sq_sqrt hα.le] at hhex
  linarith only [hE, mul_le_mul_of_nonneg_left hb (mul_pos hC hα).le, hhex,
    mul_le_mul_of_nonneg_right hm' hm, mul_le_mul_of_nonneg_right hq' hq]

end Fcc
