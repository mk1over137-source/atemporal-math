/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialTilt
public import Thermal.LeadingTiltEstimate
public import Thermal.LeadingBetween
public import Thermal.LeadingUnitPrice

@[expose] public section

/-!
# Exceptional configurations outside the assigned cores and the single-belt event
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {m n : ℕ} {δ : ℝ}

/-- At least two labels in a measurable region. -/
def twoMarks (n : ℕ) (S : Set Circle) : Set (Fin n → Circle) :=
  {y | ∃ i, y i ∈ S ∧ ∃ j, j ≠ i ∧ y j ∈ S}

theorem twoMarks_meas (n : ℕ) {S : Set Circle} (hS : MeasurableSet S) :
    MeasurableSet (twoMarks n S) := by
  rw [twoMarks, ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  rw [ofPred_and, ofPred_exists]
  apply MeasurableSet.inter (hS.preimage (measurable_pi_apply i))
  apply MeasurableSet.iUnion
  intro j
  by_cases h : j = i
  · simp [h]
  simp only [h, ne_eq, not_false_eq_true, true_and]
  exact hS.preimage (measurable_pi_apply j)

/-- Opposite narrow cap for label j in the assignment with singleton i. -/
def oppositeCap (δ : ℝ) (i j : Fin n) : Set Circle :=
  if j = i then Metric.ball (-1) δ else Metric.ball 1 δ

theorem oppositeCap_meas (δ : ℝ) (i j : Fin n) : MeasurableSet (oppositeCap δ i j) := by
  unfold oppositeCap
  split <;> exact measurableSet_ball

/-- Off all the cores and the single-belt event, with at most one belt label. -/
def sparseRemainder (m : ℕ) (δ : ℝ) : Set (Fin (m + 1) → Circle) :=
  ((⋃ i, narrowCap δ i)ᶜ \ beltE m δ) \ twoMarks (m + 1) (beltG δ)

theorem sparseRemainder_meas (m : ℕ) (δ : ℝ) : MeasurableSet (sparseRemainder m δ) :=
  (((MeasurableSet.iUnion (fun i => narrowCap_measurable δ i)).compl).diff
    (trialBelt_meas m δ)).diff (twoMarks_meas _ (measurable_beltG δ))

private theorem cap_of_not_belt {z : Circle} (h : z ∉ beltG δ) :
    z ∈ Metric.ball 1 δ ∨ z ∈ Metric.ball (-1) δ := by
  simpa only [beltG, mem_compl_iff, not_not, mem_union] using h

theorem sparse_opposite {y : Fin (m + 1) → Circle} (hy : y ∈ sparseRemainder m δ)
    (i : Fin (m + 1)) : ∃ j, y j ∈ oppositeCap δ i j := by
  by_contra! h
  have hi : y i ∉ Metric.ball (-1) δ := by simpa [oppositeCap] using h i
  have hj (j) : others i y j ∉ Metric.ball 1 δ := by
    simpa only [oppositeCap, ite_eq_right (i.succAbove_ne j), others] using h (i.succAbove j)
  have hl (j) (hn : others i y j ∉ beltG δ) : others i y j ∈ Metric.ball (-1) δ :=
    (cap_of_not_belt hn).resolve_left (hj j)
  by_cases hG : y i ∈ beltG δ
  · apply hy.1.2
    refine .inl (mem_iUnion.mpr ⟨i, hG, fun j => hl j ?_⟩)
    exact fun hc => hy.2 ⟨i, hG, i.succAbove j, i.succAbove_ne j, hc⟩
  have hu := (cap_of_not_belt hG).resolve_right hi
  by_cases h₂ : ∃ j, others i y j ∈ beltG δ
  · obtain ⟨j, hg⟩ := h₂
    apply hy.1.2
    refine .inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hu, hg, fun k hk => hl k ?_⟩⟩)
    exact fun hc => hy.2 ⟨i.succAbove j, hg, i.succAbove k,
      fun he => hk (Fin.succAbove_right_injective he), hc⟩
  apply hy.1.1
  exact mem_iUnion.mpr ⟨i, Metric.mem_ball.mp hu,
    fun j => Metric.mem_ball.mp (hl j fun h => h₂ ⟨j, h⟩)⟩

theorem sparse_bad (m : ℕ) (hδ : δ ≤ 1) :
    sparseRemainder m δ ⊆ badCount (m + 1) (Metric.ball 1 1) := by
  intro y hy
  apply badCount_iff.mpr
  rintro ⟨i, hi, hu⟩
  obtain ⟨j, hj⟩ := sparse_opposite hy i
  by_cases h : j = i
  · subst j
    rw [oppositeCap, ite_eq_left rfl] at hj
    exact (away_from_one_pole (y i)).elim
      (not_le.mpr (Metric.mem_ball.mp hi)) (not_le.mpr ((Metric.mem_ball.mp hj).trans_le hδ))
  rw [oppositeCap, ite_eq_right h] at hj
  exact h (hu j (Metric.mem_ball.mpr ((Metric.mem_ball.mp hj).trans_le hδ)))

end Thermal.Stability.Rate.Leading
