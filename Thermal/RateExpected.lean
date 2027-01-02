/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateExpectedRatio

@[expose] public section

/-!
# The two-coordinate expectation on a branch

Push one coordinate pair to the product of the two Poisson laws.
The remaining group coordinates need not be independent.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {a b : ℂ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]
  {m : ℕ} (hν : ν.real Set.univ = 2 * π)

theorem joint_cross_int (i : Fin (m + 1)) (j : Fin m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    Integrable (fun x => joint i a hb γ x * log (crossFactor a b (x i) (others i x j)))
      (Measure.pi fun _ => ν) :=
  compact_mul_int (joint_continuous i ha hb hγ)
    (coord_cross_int i (i.succAbove j) (i.succAbove_ne j).symm ha hb)

include hν

theorem joint_cross_mean (i : Fin (m + 1)) (j : Fin m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    (∫ x, joint i a hb γ x * log (crossFactor a b (x i) (others i x j))
      ∂Measure.pi (fun _ => ν)) = 0 := by
  let _ := poissonP_probability ν hν ha
  let _ := poissonP_probability ν hν hb
  let μ := Measure.pi (fun _ : Fin (m + 1) => ν)
  let Q := joint i a hb γ
  let T := fun x : Fin (m + 1) → Circle => (x i, x (i.succAbove j))
  let f := fun z : Circle × Circle => log (crossFactor a b z.1 z.2)
  have ht : Measurable T := by unfold T; fun_prop
  have hf : Measurable f := by unfold f crossFactor; fun_prop
  have hm := (joint_continuous i ha hb hγ).measurable
  have hp := joint_nonneg i ha hb γ
  have he : (law μ Q).map T = (law ν (poissonP a)).prod (law ν (poissonP b)) :=
    joint_pair ν hν i j ha hb hγ
  have hi : Integrable f ((law ν (poissonP a)).prod (law ν (poissonP b))) := by
    rw [← he, integrable_map_measure hf.aestronglyMeasurable ht.aemeasurable,
      integrable_law hm hp]
    exact joint_cross_int i j ha hb hγ
  calc
    _ = ∫ x, f (T x) ∂law μ Q := (integral_law μ hm hp (fun x => f (T x))).symm
    _ = ∫ z, f z ∂(law μ Q).map T := (integral_map ht.aemeasurable hf.aestronglyMeasurable).symm
    _ = 0 := by
      rw [he, integral_prod _ hi]
      simp only [f, mean_log_cross hν ha hb, integral_zero]

end Thermal.Stability.Rate
