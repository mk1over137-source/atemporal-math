/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SharpScaleCost

/-! # Simultaneous packing parameters for all admissible scales -/

namespace SharpTour
open Real

/-- Uniform estimates for all integer threshold exponents up to 1024. -/
theorem scales_aux (A : ℝ) (hA : 0 < A) (m : ℕ) (hm : m ≤ 1024) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {n L K : ℕ}, 0 < L → B * (L:ℝ)^7 ≤ n →
      (2:ℝ)^K ≤ 2*(n:ℝ)^2 →
      let N := n/16
      let M := Nat.sqrt ((N/L)^3)
      let δ := 1/(L:ℝ)^m
      L ≤ N ∧ 2 ≤ M ∧ 0 < δ ∧ δ ≤ 1 ∧
      A * √(log (2/δ)/N) ≤ δ^((1:ℝ)/(102400:ℕ)) ∧
      A * (1+(2:ℝ)^K * log (2/δ)/N) ≤ δ^((2:ℝ)/(102400:ℕ))*M ∧
      A * (δ^(-(1:ℝ)/(102400:ℕ)) +
        δ^(-(4:ℝ)/(102400:ℕ))*(2^K)^2*log (2/δ)/(N*M^2)) ≤ B*(L:ℝ)^5 := by
  let B := max (max 64 (32800*A^2))
    (max (1048576 * (65601*A)^2) (A*(1+131200*1048576)))
  have h64 : 64 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨B,le_trans (by norm_num : (1:ℝ) ≤ 64) h64,?_⟩
  intro n L K hL hs hK
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have big : 64*L ≤ n := by
    have ht : (L:ℝ) ≤ (L:ℝ)^7 := by
      simpa only [pow_one] using pow_le_pow_right₀ hl (by decide : 1 ≤ 7)
    exact_mod_cast (mul_le_mul h64 ht (by positivity) (by linarith only [h64])).trans hs
  let N := n/16
  let M := Nat.sqrt ((N/L)^3)
  obtain ⟨hLN,hM,hn,hq⟩ := block_sizes hL big
  obtain ⟨hp,h1,hx0,hx,hd1,hd2,hy,hz⟩ := delta_controls hl m hm
  have hn' : (n:ℝ) ≤ 32*N := by exact_mod_cast hn
  have hq' : (n:ℝ)^3 ≤ 1048576*(L:ℝ)^3*(M:ℝ)^2 := by exact_mod_cast hq
  have hN : (0:ℝ) < N := by exact_mod_cast hL.trans_le hLN
  have hpM : (0:ℝ) < M := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hM
  have hpn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨hLN,hM,hp,h1,?_,?_,?_⟩
  · refine (first_cost hA hl hN hx hn' ?_).trans hd1
    exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (by positivity)).trans hs
  · refine (second_cost hA hl hpn hN hpM.le hx0 hx hn' hK hq' ?_).trans
      (mul_le_mul_of_nonneg_right hd2 hpM.le)
    exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity)).trans hs
  · refine (count_cost hA hl hN hpM hx0 hx hy hz (by positivity) hn'
      (by positivity) hK hq').trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

/-- All size and error conditions for dyadic packing at rank 102400.
One constant suffices at every scale and every allowed modulus. -/
theorem scales (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {n L K : ℕ}, 0 < L → B * (L:ℝ)^7 ≤ n →
      (2:ℝ)^K ≤ 2*(n:ℝ)^2 →
      let N := n/16
      let M := Nat.sqrt ((N/L)^3)
      let δ := 1/(L:ℝ)^1024
      L ≤ N ∧ 2 ≤ M ∧ 0 < δ ∧ δ ≤ 1 ∧
      A * √(log (2/δ)/N) ≤ δ^((1:ℝ)/(102400:ℕ)) ∧
      A * (1+(2:ℝ)^K * log (2/δ)/N) ≤ δ^((2:ℝ)/(102400:ℕ))*M ∧
      A * (δ^(-(1:ℝ)/(102400:ℕ)) +
        δ^(-(4:ℝ)/(102400:ℕ))*(2^K)^2*log (2/δ)/(N*M^2)) ≤ B*(L:ℝ)^5 :=
  scales_aux A hA 1024 le_rfl

end SharpTour
