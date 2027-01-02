/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Finite logarithmic energy forces power sums to come from disk parameters
-/

noncomputable section

namespace Thermal.Angle

private def FiniteCost (u : ℕ → ℂ) := Summable fun k => ‖u k‖ ^ 2 / ((k : ℝ) + 1)

variable {u v : ℕ → ℂ}

private theorem FiniteCost.shift (h : FiniteCost u) : FiniteCost (fun k => u (k+1)) := by
  unfold FiniteCost at h ⊢
  have h' := (summable_nat_add_iff 1).mpr h
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (h'.mul_left 2)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg ‖u (k + 1)‖)]

private theorem FiniteCost.mul (h : FiniteCost u) (c : ℂ) :
    FiniteCost (fun k => c * u k) := by
  unfold FiniteCost at h ⊢
  simpa only [norm_mul, mul_pow, mul_div_assoc] using h.mul_left (‖c‖ ^ 2)

private theorem FiniteCost.sub (h : FiniteCost u) (h' : FiniteCost v) :
    FiniteCost (fun k => u k - v k) := by
  unfold FiniteCost at h h' ⊢
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) ((h.add h').mul_left 2)
  rw [← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u k) (v k)) 2).trans ?_
  nlinarith [sq_nonneg (‖u k‖ - ‖v k‖)]

private theorem geometric_disk {a c : ℂ} (hc : c ≠ 0)
    (h : FiniteCost (fun k => c * a^(k+1))) : ‖a‖ < 1 := by
  have hg : FiniteCost (fun k => a^(k+1)) := by
    simpa only [inv_mul_cancel_left₀ hc] using h.mul c⁻¹
  by_contra! hge
  apply Real.not_summable_one_div_natCast
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hg
  rw [Nat.cast_add, Nat.cast_one, norm_pow]
  exact div_le_div_of_nonneg_right (one_le_pow₀ (one_le_pow₀ hge)) (by positivity)

variable {n : ℕ} {a : Fin n → ℂ}

private theorem annihilate (h : FiniteCost (fun k => ∑ i, (a i)^(k+1))) (s : Finset (Fin n)) :
    FiniteCost (fun k => ∑ i, (∏ j ∈ s, (a i - a j)) * (a i)^(k+1)) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert b s hb ih =>
    have he (k : ℕ) :
        (∑ i, (∏ j ∈ insert b s, (a i - a j)) * (a i)^(k+1)) =
        (∑ i, (∏ j ∈ s, (a i - a j)) * (a i)^(k+1+1)) -
        a b * ∑ i, (∏ j ∈ s, (a i - a j)) * (a i)^(k+1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.prod_insert hb, pow_succ (a i) (k+1)]
      ring
    simp_rw [he]
    exact ih.shift.sub (ih.mul (a b))

/-- The weighted square sum excludes both exterior and boundary roots. Applying
one shift minus each other parameter isolates all copies of a given root. -/
theorem power_disk (hs : Summable (fun k : ℕ =>
    ‖∑ i, (a i)^(k+1)‖ ^ 2 / ((k : ℝ) + 1))) (i : Fin n) : ‖a i‖ < 1 := by
  let s := Finset.univ.filter (fun j => a j ≠ a i)
  let t := Finset.univ.filter (fun j => a j = a i)
  let b := ∏ j ∈ s, (a i - a j)
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (Finset.mem_filter.mp hj).2.symm
  have hti : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have ht : t.card ≠ 0 := (Finset.card_pos.mpr ⟨i, hti⟩).ne'
  have h := annihilate hs s
  have he (k : ℕ) : (∑ l, (∏ j ∈ s, (a l - a j)) * (a l)^(k+1)) =
      (t.card : ℂ) * b * (a i)^(k+1) := by
    rw [← Finset.sum_filter_of_ne (p := fun l => a l = a i) (by
      intro l _ hl
      by_contra hne
      exact hl (by rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
        (sub_self _), zero_mul]))]
    refine (Finset.sum_congr (s₂ := t) rfl (g := fun _ => b * (a i)^(k+1)) ?_).trans ?_
    · intro l hl
      rw [(Finset.mem_filter.mp hl).2]
    · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  simp_rw [he] at h
  exact geometric_disk (mul_ne_zero (Nat.cast_ne_zero.mpr ht) hb) h

end Thermal.Angle
