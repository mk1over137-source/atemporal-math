/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltEvents

@[expose] public section

/-!
# Uniform control of the cross factors

At fixed aperture every denominator is separated from zero. At zero
width every factor equals one if all unmarked labels are at their poles.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {m n : ℕ} {δ d : ℝ} {i l : Fin n} {y : Fin n → Circle}

theorem cap_apart {z w : Circle} (hδ : δ ≤ 1) (hz : dist z w < δ) :
    1 ≤ dist z (-w) := by
  have hh := antipodal_squares z w
  nlinarith [dist_nonneg (x := z) (y := -w), dist_nonneg (x := z) (y := w)]

theorem marked_far (hδ : δ ≤ 1) (h : y ∈ marked i l δ) (j : Fin n) :
    δ ≤ dist (y j) (-signAt i j) := by
  by_cases hj : j = l
  · subst j
    obtain ⟨ha,hb⟩ := belt_dist h.1
    unfold signAt
    split
    · exact hb
    simpa only [neg_neg] using ha
  exact hδ.trans (cap_apart hδ (h.2 j hj))

private theorem denom {z : Circle} (hd : d ≤ 1 / 2) (hz : 0 < dist z (-1)) :
    ‖1 - south d * (z : ℂ)‖ ≠ 0 := by
  have h : 0 < 1 - d := by linarith
  have hs : 0 < ‖1 - south d * (z : ℂ)‖ ^ 2 := by
    rw [south_denom]
    positivity
  exact fun he => hs.ne' (by rw [he]; norm_num)

private theorem denom' {z : Circle} (hd : d ≤ 1 / 2) (hz : 0 < dist z 1) :
    ‖1 - -south d * (z : ℂ)‖ ≠ 0 := by
  have h : 0 < dist (-z) (-1) := by
    change 0 < dist ((-z : Circle) : ℂ) ((-1 : Circle) : ℂ)
    rw [Circle.coe_neg, Circle.coe_neg, dist_neg_neg]
    exact hz
  simpa only [Circle.coe_neg, mul_neg, neg_mul] using denom hd h

/-- The configuration part of the compact region. -/
private def away (i : Fin n) (δ : ℝ) : Set (Fin n → Circle) :=
  {y | ∀ j, δ ≤ dist (y j) (-signAt i j)}

private def region (i : Fin n) (δ : ℝ) : Set (ℝ × ℝ × (Fin n → Circle)) :=
  Icc (1 / 2) 1 ×ˢ Icc 0 (1 / 2) ×ˢ away i δ

private theorem compact_region (i : Fin n) (δ : ℝ) : IsCompact (region i δ) := by
  have hc : IsClosed (away i δ) := by
    simp only [away, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_apply j).dist continuous_const)
  exact isCompact_Icc.prod (isCompact_Icc.prod hc.isCompact)

private def cross (i : Fin (m + 1)) (q : ℝ × ℝ × (Fin (m + 1) → Circle)) : ℝ :=
  crossProduct i (-south q.2.1) (south q.2.1) q.1 q.2.2

private theorem cross_continuous (i : Fin (m + 1)) (hδ : 0 < δ) :
    ContinuousOn (cross i) (region i δ) := by
  unfold cross crossProduct
  refine continuousOn_finsetProd _ fun j _ q hq => ContinuousAt.continuousWithinAt ?_
  have ha := hδ.trans_le (hq.2.2 i)
  have hb := hδ.trans_le (hq.2.2 (i.succAbove j))
  rw [signAt, ite_eq_left rfl] at ha
  rw [signAt, ite_eq_right (i.succAbove_ne j), neg_neg] at hb
  have hden := mul_ne_zero (denom hq.2.1.2 ha) (denom' hq.2.1.2 hb)
  have hγ := one_half_pos.trans_le hq.1.1
  refine ContinuousAt.rpow ?_ (by fun_prop) (Or.inr (mul_pos two_pos hγ))
  unfold crossFactor others south
  fun_prop (disch := exact hden)

private theorem cross_one {z w : Circle} (hz : 0 < dist z (-1)) (hw : 0 < dist w 1)
    (he : z = 1 ∨ w = -1) : crossFactor 1 (-1) z w = 1 := by
  have h₁ : ‖1 - (-1 : ℂ) * (z : ℂ)‖ = dist z (-1) := by
    change _ = dist (z : ℂ) ((-1 : Circle) : ℂ)
    rw [Circle.coe_neg, Circle.coe_one, dist_eq_norm, neg_one_mul, sub_neg_eq_add,
      sub_neg_eq_add, add_comm]
  have h₂ : ‖1 - (1 : ℂ) * (w : ℂ)‖ = dist w 1 := by
    change _ = dist (w : ℂ) ((1 : Circle) : ℂ)
    rw [Circle.coe_one, dist_eq_norm, one_mul, norm_sub_rev]
  have h₃ : ‖1 - (1 : ℂ) * (starRingEnd ℂ) (-1)‖ = 2 := by
    norm_num
  rw [crossFactor, h₁, h₂, h₃, div_eq_iff (mul_pos hz hw).ne']
  rcases he with rfl | rfl
  · rw [poles_apart, dist_comm 1 w, one_mul]
  rw [dist_comm (-1) 1, poles_apart, mul_comm 2, one_mul]

private theorem cross_ideal {i l : Fin (m + 1)} {y : Fin (m + 1) → Circle}
    (hδ : 0 < δ) (h : y ∈ away i δ) (hp : ∀ j, j ≠ l → y j = signAt i j) (g : ℝ) :
    cross i (g, 0, y) = 1 := by
  have ha := hδ.trans_le (h i)
  rw [signAt, ite_eq_left rfl] at ha
  have hs : south 0 = -1 := by simp [south]
  simp only [cross, crossProduct, hs, neg_neg, others]
  refine Finset.prod_eq_one fun j _ => ?_
  have hb := hδ.trans_le (h (i.succAbove j))
  rw [signAt, ite_eq_right (i.succAbove_ne j), neg_neg] at hb
  have he : y i = 1 ∨ y (i.succAbove j) = -1 := by
    by_cases hi : i = l
    · subst l
      right
      rw [hp _ (i.succAbove_ne j), signAt, ite_eq_right (i.succAbove_ne j)]
    left
    rw [hp _ hi, signAt, ite_eq_left rfl]
  rw [cross_one ha hb he, Real.one_rpow]

private theorem ideal_point {i l : Fin n} {r : ℝ} (hδ : δ ≤ 1) (h : y ∈ marked i l δ)
    (hr : 0 < r) (hm : ∀ j, j ≠ l → dist (y j) (signAt i j) < r) :
    ∃ w ∈ away i δ, dist y w < r ∧ ∀ j, j ≠ l → w j = signAt i j := by
  let w (j) := if j = l then y j else signAt i j
  have he (j) (hj : j ≠ l) : w j = signAt i j := ite_eq_right hj
  refine ⟨w, ?_, (dist_pi_lt_iff hr).mpr ?_, he⟩
  · intro j
    by_cases hj : j = l
    · rw [show w j = y j from ite_eq_left hj]
      exact marked_far hδ h j
    rw [he j hj]
    have h₀ : dist (signAt i j) (-signAt i j) = 2 := by
      unfold signAt
      split
      · exact poles_apart
      rw [neg_neg, dist_comm, poles_apart]
    linarith
  intro j
  by_cases hj : j = l
  · rwa [show w j = y j from ite_eq_left hj, dist_self]
  rw [he j hj]
  exact hm j hj

/-- A bound everywhere on the event and a modulus of approximation by
one on the part where all the other labels are near their assigned poles. -/
theorem cross_control (i l : Fin (m + 1)) (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧
      ∀ γ ∈ Icc (1 / 2 : ℝ) 1, ∀ x : ℝ, width x < r →
      ∀ y ∈ marked i l δ,
        |crossProduct i (poleAt x) (-poleAt x) γ y| ≤ B ∧
        ((∀ j, j ≠ l → dist (y j) (signAt i j) < r) →
          |crossProduct i (poleAt x) (-poleAt x) γ y - 1| ≤ ε) := by
  have hc := compact_region i δ
  have hf := cross_continuous i hδ
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨|B|, abs_nonneg _, fun ε hε => ?_⟩
  obtain ⟨s, hs, hh⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨min δ (min (1 / 2) s), lt_min hδ (lt_min one_half_pos hs), min_le_left _ _,
    fun γ hg x hx y hy => ?_⟩
  obtain ⟨_, hd, hx'⟩ := (lt_min_iff.mp hx).imp_right lt_min_iff.mp
  have hp : 0 < width x := exp_pos _
  have q : (γ, width x, y) ∈ region i δ := ⟨hg, ⟨hp.le,hd.le⟩, marked_far hu hy⟩
  have he : cross i (γ, width x, y) = crossProduct i (poleAt x) (-poleAt x) γ y := by
    simp only [cross, south, poleAt, neg_neg]
  rw [← he, ← Real.norm_eq_abs]
  refine ⟨(hB _ q).trans (le_abs_self _), fun h => ?_⟩
  obtain ⟨w, hw, hdist, hw'⟩ := ideal_point hu hy hs fun j hj =>
    (h j hj).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hd' : dist (γ, width x, y) (γ, (0 : ℝ), w) < s := by
    simp only [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos hp]
    exact ⟨hs, hx', hdist⟩
  have ht := hh _ q (γ, 0, w) ⟨hg, ⟨le_rfl, one_half_pos.le⟩, hw⟩ hd'
  rw [cross_ideal hδ hw hw' γ, Real.dist_eq] at ht
  exact ht.le

end Thermal.Stability.Rate.Leading.Belt
