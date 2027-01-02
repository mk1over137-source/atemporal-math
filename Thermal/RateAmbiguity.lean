/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateLabel

@[expose] public section

/-!
# The entropy of a finite mixture at one point

Keep the logarithm of the number of labels and an explicit off-diagonal
remainder, including points where every density is zero.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {X : Type*}

/-- Uniform mixture, with the same base measure on every branch. -/
def mixture (Q : Fin n → X → ℝ) (x : X) : ℝ :=
  (∑ i, Q i x) / (n : ℝ)

/-- Upper estimate on one summand before averaging. -/
def labelCost (Q : Fin n → X → ℝ) (i : Fin n) (x : X) : ℝ :=
  Q i x * log (Q i x) - Q i x * log n +
    2 * ∑ k ∈ Finset.univ.erase i, √(Q i x * Q k x)

variable {Q : Fin n → X → ℝ}

theorem mixture_nonneg (hp : ∀ i x, 0 ≤ Q i x) (x : X) : 0 ≤ mixture Q x :=
  div_nonneg (Finset.sum_nonneg fun i _ => hp i x) (Nat.cast_nonneg _)

theorem label_contribution (hn : 0 < n) (hp : ∀ i x, 0 ≤ Q i x) (i : Fin n) (x : X) :
    Q i x * log (mixture Q x) ≤ labelCost Q i x := by
  rcases (hp i x).eq_or_lt with hi | hi
  · simp [labelCost, ← hi]
  have ht := hi.trans_le (Finset.single_le_sum (s := Finset.univ)
    (f := fun k => Q k x) (fun k _ => hp k x) (Finset.mem_univ i))
  rw [mixture, log_div ht.ne' (by positivity), mul_sub, labelCost, sub_add_eq_add_sub]
  exact sub_le_sub (label_bound (fun k => hp k x) i) le_rfl

theorem mixture_log_bound (hn : 0 < n) (hp : ∀ i x, 0 ≤ Q i x) (x : X) :
    mixture Q x * log (mixture Q x) ≤ mixture (labelCost Q) x := by
  unfold mixture
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    label_contribution hn hp i x) (Nat.cast_nonneg _)

end Thermal.Stability.Rate
