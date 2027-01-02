/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSequenceLaw

@[expose] public section

/-!
# A narrow window around the mean contains at most one integer
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {c δ a : ℝ} {p : ℕ → ℝ}

theorem count_near_unique {i k : ℕ} (hi : |(i : ℝ) - a| < 1 / 32)
    (hk : |(k : ℝ) - a| < 1 / 32) : i = k := by
  obtain ⟨hi₁, hi₂⟩ := abs_lt.mp hi
  obtain ⟨hk₁, hk₂⟩ := abs_lt.mp hk
  have h : (i : ℝ) < k + 1 := by linarith only [hi₂, hk₁]
  have g : (k : ℝ) < i + 1 := by linarith only [hk₂, hi₁]
  norm_cast at h g
  omega

theorem dominant_count (hn : 1 / 16 ≤ a) (hm : a ≤ (n : ℝ) - 1 / 16)
    (hc₀ : 0 ≤ c) (hp : (∑ i ∈ Finset.range (n + 1), p i) = 1)
    (hc : ((n : ℝ) + 1) * c < min 1 δ)
    (h : ∀ i ≤ n, c ≤ p i → |(i : ℝ) - a| < 1 / 32) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ 1 - p k < δ := by
  obtain ⟨hc₁, hc₂⟩ := lt_min_iff.mp hc
  have he : ∃ k ∈ Finset.range (n + 1), c ≤ p k := by
    by_contra! he
    have ht := Finset.sum_le_sum (fun i hi => (he i hi).le)
    rw [hp] at ht
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at ht
    exact hc₁.not_ge ht
  obtain ⟨k, hk, hpk⟩ := he
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hw := h k hle hpk
  obtain ⟨hw₁, hw₂⟩ := abs_lt.mp hw
  have hpos : (0 : ℝ) < k := by linarith only [hn, hw₁]
  have hlt : (k : ℝ) < n := by linarith only [hm, hw₂]
  refine ⟨k, by exact_mod_cast hpos, by exact_mod_cast hlt, ?_⟩
  have hb : (∑ i ∈ Finset.range (n + 1), p i) ≤
      ∑ i ∈ Finset.range (n + 1), ((if i = k then p i else 0) + c) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases e : i = k
    · rw [ite_eq_left e]
      exact le_add_of_nonneg_right hc₀
    rw [ite_eq_right e, zero_add]
    exact le_of_not_ge fun hi' => e (count_near_unique
      (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hi') hw)
  rw [hp, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hk, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hb
  linarith only [hb, hc₂]
end Thermal.Stability.Rate
