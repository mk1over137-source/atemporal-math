/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SharpLevels
import SharpFourier

/-! # From exceptional frequencies to a conditional atom bound -/

open Equiv Finset EightTrials CassonGauss ShuffleCS Trigap DyadicPack
open scoped BigOperators
namespace SharpTour
noncomputable section

/-- At larger scales the whole grid costs at most a fourteenth power. -/
theorem all_levels {n K : ℕ} {B D : ℝ} (hB : 1 ≤ B)
    (hK : (2:ℝ)^K ≤ 2*(n:ℝ)^2) (f : ℕ → ℝ)
    (h : ∀ L : ℕ, 0 < L → B * (L:ℝ)^7 ≤ n →
      (#{a ∈ range (2^K) | D / (L:ℝ)^16 < f a} : ℝ) ≤ B * L^5)
    (L : ℕ) (hL : 0 < L) :
    (#{a ∈ range (2^K) | D / (L:ℝ)^16 < f a} : ℝ) ≤ (2*B^2) * L^14 := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hb : 0 < B := by linarith
  by_cases hs : B * (L:ℝ)^7 ≤ n
  · apply (h L hL hs).trans
    have : B ≤ 2*B^2 := by nlinarith
    exact mul_le_mul this (pow_le_pow_right₀ h1 (by decide)) (by positivity) (by positivity)
  have hz : (n:ℝ) ≤ B * (L:ℝ)^7 := (not_le.mp hs).le
  apply le_trans (b := ((range (2^K)).card:ℝ))
  · exact_mod_cast card_filter_le _ _
  rw [card_range, Nat.cast_pow, Nat.cast_ofNat]
  apply hK.trans
  apply le_trans (b := 2 * (B * (L:ℝ)^7)^2) (by gcongr)
  rw [mul_pow,← pow_mul, mul_assoc]

theorem conditional {n K : ℕ} (hn : 0 < n) (hQ : n^2 ≤ 2^K)
    (C : Cross (Fin n)) (ω : Perm (Fin n)) (tie : Tie n)
    (hi : ∀ v, ∃ z : ℤ, tourSum C tie v = z) (u : ℝ)
    {cost : ℝ} (hs : ∑ a ∈ range (2^K), height C ω tie K a ≤ cost) :
    (𝔼 y, if scoreTour le_rfl ω C tie y = u then (1:ℝ) else 0) ≤ cost / (n:ℝ)^2 := by
  apply (atom_grid (scoreTour le_rfl ω C tie) (fun y => hi _) u
    (show 0 < (2:ℕ)^K by positivity)).trans
  have hl : (n:ℝ)^2 ≤ (↑((2:ℕ)^K):ℝ) := by exact_mod_cast hQ
  apply div_le_div₀ _ _ (by positivity) hl
  · apply le_trans _ hs
    exact sum_nonneg fun _ _ => norm_nonneg _
  · simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact hs

end
end SharpTour
