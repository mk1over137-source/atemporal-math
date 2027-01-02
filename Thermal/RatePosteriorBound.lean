/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RatePosteriorMass

@[expose] public section

/-!
# A pointwise union estimate after restriction
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {p : ℝ} {P : (Fin n → Circle) → ℝ}
  {E : Set (Fin n → Circle)}

theorem retained_dom (hP : ∀ x, 0 ≤ P x) (hp : 0 ≤ p) (hq : p < 1)
    {x : Fin n → Circle} (hx : x ∉ E) : P x ≤ retained p E P x := by
  unfold retained
  split
  · exact le_rfl
  simp only [Set.indicator_of_mem (Set.mem_compl hx)]
  exact le_mul_of_one_le_left (hP x) ((one_le_inv₀ (sub_pos.mpr hq)).mpr
    (sub_le_self _ hp))

theorem switch_le (hP : ∀ x, 0 ≤ P x) (hp : 0 ≤ p) (hq : p < 1)
    {S I : Set Circle} (x : Fin n → Circle) :
    (badCount n I).indicator P x ≤ (badCount n S).indicator P x +
      (someIn n ((S \ I) ∪ (I \ S))).indicator (retained p (badCount n S) P) x := by
  have hg (y) : 0 ≤ retained p (badCount n S) P y := by
    unfold retained
    split
    · exact hP _
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq.le))
      (Set.indicator_nonneg (fun z _ => hP z) y)
  have hu := Set.indicator_nonneg (s := someIn n ((S \ I) ∪ (I \ S))) (fun z _ => hg z) x
  by_cases h : x ∈ badCount n I
  · rw [Set.indicator_of_mem h]
    by_cases k : x ∈ badCount n S
    · rw [Set.indicator_of_mem k]
      exact le_add_of_nonneg_right hu
    rw [Set.indicator_of_notMem k, zero_add, Set.indicator_of_mem (changed_count k h)]
    exact retained_dom hP hp hq k
  rw [Set.indicator_of_notMem h]
  exact add_nonneg (Set.indicator_nonneg (fun z _ => hP z) x) hu
end Thermal.Stability.Rate
