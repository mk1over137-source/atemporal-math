/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchLowerWalk
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Supersolutions of the stage walk bound the stage sum

A state of the walk has `t` pairs, of which `j` are in the current stage, and `p` open slots.
After `s` decisions `s + (j + p) = 3 * t + 1`. Closing a slot has weight `2/3` and inserting a
pair has weight `1/3 * (1 - (j + 1) / (2 * (t + 1)))`.
-/

namespace Stretched.AiryUpper

open StretchLower

/-- A potential `Ψ s t j p` that does not increase in the mean along the walk, does not change
when a new stage begins, and is at least `(2/3) ^ (j + p)` when all `n` pairs are placed,
bounds the number of ways to finish from every state. -/
theorem refined_le_of_super {n : ℕ} {Ψ : ℕ → ℕ → ℕ → ℕ → ℝ} (hpos : ∀ s t j p, 0 ≤ Ψ s t j p)
    (hstage : ∀ s t j, Ψ s t 0 j = Ψ s t j 0)
    (hend : ∀ s j p, s + (j + p) = 3 * n + 1 → (2 / 3 : ℝ) ^ (j + p) ≤ Ψ s n j p)
    (hstep : ∀ s t j p, s + (j + (p + 1)) = 3 * t + 1 → j ≤ t →
      2 / 3 * Ψ (s + 1) t j p + 1 / 3 * ((1 - ((j : ℝ) + 1) / (2 * ((t : ℝ) + 1))) *
        Ψ (s + 1) (t + 1) (j + 1) (p + 2)) ≤ Ψ s t j (p + 1))
    (m j p r s : ℕ) (hn : m + j + r = n) (hs : s + (j + p) = 3 * (m + j) + 1) :
    (refined m j p r : ℝ) ≤
      27 ^ r * ((n.factorial : ℝ) / (m + j).factorial) * (3 / 2) ^ (j + p) * Ψ s (m + j) j p := by
  match r, p with
  | 0, p =>
    rw [add_zero] at hn
    have hne : (n.factorial : ℝ) ≠ 0 := by positivity
    have h := mul_le_mul_of_nonneg_left (hend s j p (by omega))
      (show (0 : ℝ) ≤ (3 / 2) ^ (j + p) by positivity)
    rw [← mul_pow, show (3 / 2 * (2 / 3) : ℝ) = 1 by norm_num, one_pow] at h
    simpa [refined_zero, hn, div_self hne] using h
  | r + 1, 0 =>
    match j with
    | 0 =>
      rw [refined_no_slot, stageCount_no_slot, Nat.cast_zero]
      exact mul_nonneg (by positivity) (hpos _ _ _ _)
    | j + 1 =>
      have h := refined_le_of_super hpos hstage hend hstep (m + (j + 1)) 0 (j + 1) (r + 1) s
        (by omega) (by omega)
      rw [refined_start, ← refined_no_slot] at h
      simpa [hstage] using h
  | r + 1, p + 1 =>
    have h1 := refined_le_of_super hpos hstage hend hstep m j p (r + 1) (s + 1) (by omega)
      (by omega)
    have h2 := refined_le_of_super hpos hstage hend hstep m (j + 1) (p + 2) r (s + 1) (by omega)
      (by omega)
    have h3 := hstep s (m + j) j p hs (by omega)
    have hf : (((m + j + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + j + 1) * (m + j).factorial := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hf0 : (0 : ℝ) < (m + j).factorial := by positivity
    have ht : (0 : ℝ) < (m : ℝ) + j + 1 := by positivity
    set Q : ℝ := 27 ^ (r + 1) * ((n.factorial : ℝ) / (m + j).factorial) * (3 / 2) ^ (j + (p + 1))
      with hQ
    rw [refined_step]
    push_cast at h3 ⊢
    calc _ ≤ 27 ^ (r + 1) * ((n.factorial : ℝ) / (m + j).factorial) * (3 / 2) ^ (j + p) *
            Ψ (s + 1) (m + j) j p + 2 * (2 * m + j + 1) *
          (27 ^ r * ((n.factorial : ℝ) / (m + (j + 1)).factorial) * (3 / 2) ^ (j + 1 + (p + 2)) *
            Ψ (s + 1) (m + (j + 1)) (j + 1) (p + 2)) := by gcongr
      _ = Q * (2 / 3 * Ψ (s + 1) (m + j) j p + 1 / 3 * ((1 - ((j : ℝ) + 1) /
          (2 * ((m : ℝ) + j + 1))) * Ψ (s + 1) (m + j + 1) (j + 1) (p + 2))) := by
          rw [hQ, ← add_assoc m j 1, hf, show j + 1 + (p + 2) = j + p + 3 by omega,
            show j + (p + 1) = j + p + 1 by omega, pow_add _ (j + p) 3, pow_succ _ (j + p)]
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
termination_by (r, j + p, j)

end Stretched.AiryUpper
