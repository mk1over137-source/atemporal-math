/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBalanced

@[expose] public section

/-!
# A one-coordinate bound for the loss in the restricted core
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {m : ℕ} {δ : ℝ} {i : Fin (m + 1)} {y : Fin (m + 1) → Circle}

/-- The good assignment with a variable chord radius. -/
def narrowCap (δ : ℝ) (i : Fin (m + 1)) : Set (Fin (m + 1) → Circle) :=
  {y | dist (y i) 1 < δ ∧ ∀ j, dist (others i y j) (-1) < δ}

/-- Fraction of a single assignment retained inside both caps. -/
def narrowKept (δ : ℝ) (i : Fin (m + 1)) : (Fin (m + 1) → Circle) → ℝ :=
  (narrowCap δ i).indicator (coreFactor i)

theorem narrowCap_measurable (δ : ℝ) (i : Fin (m + 1)) : MeasurableSet (narrowCap δ i) := by
  unfold narrowCap
  rw [ofPred_and, ofPred_forall]
  apply MeasurableSet.inter (measurableSet_lt (by fun_prop) measurable_const)
  exact MeasurableSet.iInter fun j => measurableSet_lt
    (by unfold others; fun_prop) measurable_const

theorem narrowKept_le (hδ : δ ≤ 1) (i : Fin (m + 1)) (y : Fin (m + 1) → Circle) :
    narrowKept δ i y ≤ kept i y := by
  by_cases hy : y ∈ narrowCap δ i
  · have h : y ∈ capEvent i := ⟨hy.1.trans_le hδ, fun j => (hy.2 j).trans_le hδ⟩
    rw [narrowKept, kept, indicator_of_mem hy, indicator_of_mem h]
  rw [narrowKept, indicator_of_notMem hy]
  exact kept_nonneg _ _

/-- A single loss bound. The constant value off the cap pays for a failed assignment. -/
def capPenalty (m : ℕ) (δ : ℝ) (c z : Circle) : ℝ :=
  if dist z c < δ then m * dist z c ^ 2 else 1

theorem capPenalty_measurable (m : ℕ) (δ : ℝ) (c : Circle) : Measurable (capPenalty m δ c) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

theorem capPenalty_nonneg (m : ℕ) (δ : ℝ) (c z : Circle) : 0 ≤ capPenalty m δ c z := by
  unfold capPenalty
  split <;> positivity

theorem capPenalty_integrable {μ : Measure Circle} [IsFiniteMeasure μ]
    (m : ℕ) (δ : ℝ) (c : Circle) : Integrable (capPenalty m δ c) μ := by
  refine (integrable_const (4 * (m : ℝ) + 1)).mono'
    (capPenalty_measurable m δ c).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (capPenalty_nonneg m δ c z)]
  unfold capPenalty
  split
  · linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (chord_le_two z c) 2) (Nat.cast_nonneg m)]
  exact le_add_of_nonneg_left (by positivity)

private theorem chord_penalty (z w : Circle) :
    1 - chordSq z w ≤ dist z 1 ^ 2 + dist w (-1) ^ 2 := by
  have ht := dist_triangle z 1 (-w)
  have hd : dist (1 : Circle) (-w) = dist w (-1) := by
    rw [dist_comm]
    change dist ((-w : Circle) : ℂ) ((1 : Circle) : ℂ) = dist (w : ℂ) ((-1 : Circle) : ℂ)
    rw [Circle.coe_neg, Circle.coe_neg]
    simpa only [neg_neg] using dist_neg_neg (w : ℂ) (-((1 : Circle) : ℂ))
  rw [hd] at ht
  have hh := pow_le_pow_left₀ dist_nonneg ht 2
  rw [chord_square, Circle.coe_neg, map_neg, mul_neg, Complex.neg_re] at hh
  rw [chord_loss]
  linarith only [hh, sq_nonneg (dist z 1 - dist w (-1)), sq_nonneg (dist z 1),
    sq_nonneg (dist w (-1))]

/-- Only dist² integrated *inside* a cap is charged at the assigned pole. -/
theorem narrowKept_lower (δ : ℝ) (i : Fin (m + 1)) (y : Fin (m + 1) → Circle) :
    1 - (capPenalty m δ 1 (y i) + ∑ j, capPenalty 1 δ (-1) (others i y j)) ≤
      narrowKept δ i y := by
  unfold narrowKept
  by_cases hy : y ∈ narrowCap δ i
  · rw [indicator_of_mem hy]
    have hl := prod_loss Finset.univ
      (fun j => chordSq_nonneg (y i) (others i y j))
      (fun j => chordSq_le_one (y i) (others i y j))
    have ht := hl.trans (Finset.sum_le_sum fun j _ => chord_penalty (y i) (others i y j))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at ht
    have he (j) : capPenalty 1 δ (-1) (others i y j) = dist (others i y j) (-1) ^ 2 := by
      rw [capPenalty, ite_eq_left (hy.2 j), Nat.cast_one, one_mul]
    simp_rw [he]
    rw [capPenalty, ite_eq_left hy.1, coreFactor]
    linarith only [ht]
  rw [indicator_of_notMem hy, sub_nonpos]
  have h₁ (j) := capPenalty_nonneg 1 δ (-1) (others i y j)
  by_cases hi : dist (y i) 1 < δ
  · have ht : ¬∀ j, dist (others i y j) (-1) < δ := fun h => hy ⟨hi, h⟩
    obtain ⟨j, hj⟩ := not_forall.mp ht
    refine le_add_of_nonneg_of_le (capPenalty_nonneg ..) (le_trans ?_
      (Finset.single_le_sum (fun k _ => h₁ k) (Finset.mem_univ j)))
    rw [capPenalty, ite_eq_right hj]
  rw [capPenalty, ite_eq_right hi]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => h₁ k)

theorem narrowCap_off_count (hδ : δ ≤ 1) (hy : y ∈ narrowCap δ i) :
    y ∉ badCount (m + 1) (Metric.ball (1 : Circle) 1) := by
  intro he
  apply badCount_iff.mp he
  refine ⟨i, Metric.mem_ball.mpr (hy.1.trans_le hδ), fun j hj => ?_⟩
  by_contra hn
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hn
  exact (away_from_one_pole (others i y k)).elim
    (not_le.mpr (Metric.mem_ball.mp hj)) (not_le.mpr ((hy.2 k).trans_le hδ))

theorem narrowCap_off_belt (hy : y ∈ narrowCap δ i) :
    y ∉ beltE m δ := by
  have hh (k : Fin (m + 1)) : y k ∉ beltG δ := by
    by_cases hk : k = i
    · exact fun h => h (.inl (hk.symm ▸ Metric.mem_ball.mpr hy.1))
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    exact fun h => h (.inr (Metric.mem_ball.mpr (hy.2 j)))
  rintro (h | h)
  · obtain ⟨k, hk⟩ := mem_iUnion.mp h
    exact hh k hk.1
  obtain ⟨k, hk⟩ := mem_iUnion.mp h
  obtain ⟨j, hj⟩ := mem_iUnion.mp hk
  exact hh (k.succAbove j) hj.2.1

end Thermal.Stability.Rate.Leading
