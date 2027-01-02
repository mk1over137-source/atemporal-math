/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOverlapBound

@[expose] public section

/-!
# A pointwise label bound

In a finite family of nonnegative weights the ambiguity of one
selected label is bounded using the other labels only.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {p q : ℝ} {n : ℕ}

theorem log_comparison (hp : 0 < p) (hq : 0 < q) :
    p * log q ≤ p * log p + 2 * (√(p * q) - p) := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr (div_pos hq hp))
  rw [log_sqrt (div_pos hq hp).le, log_div hq.ne' hp.ne'] at h
  have he : p * √(q / p) = √(p * q) := by
    conv_lhs => lhs; rw [← sqrt_sq hp.le]
    rw [← sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  linarith only [mul_le_mul_of_nonneg_left h hp.le, he]

theorem root_sum_bound {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    √(∑ i, w i) ≤ ∑ i, √(w i) := by
  refine sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun _ _ => sqrt_nonneg _), ?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => √(w i)) (fun _ _ => sqrt_nonneg _)
  simpa only [fun i => sq_sqrt (hw i)] using h

theorem label_bound {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    w i * log (∑ k, w k) ≤ w i * log (w i) +
      2 * ∑ k ∈ Finset.univ.erase i, √(w i * w k) := by
  rcases (hw i).eq_or_lt with hi | hi
  · simp [← hi]
  have ht := hi.trans_le (Finset.single_le_sum (s := Finset.univ)
    (f := w) (fun k _ => hw k) (Finset.mem_univ i))
  refine (log_comparison hi ht).trans ?_
  apply add_le_add le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i), ← sq, sqrt_sq hi.le]
  exact sub_le_sub (root_sum_bound (fun k => mul_nonneg hi.le (hw k))) le_rfl

end Thermal.Stability.Rate
