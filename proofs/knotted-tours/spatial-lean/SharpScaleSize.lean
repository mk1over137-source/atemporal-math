/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import DyadicPackLemma

/-! # Integer block sizes and the square-root cutoff at the tour scales -/

namespace SharpTour
open Real

theorem block_sizes {n L : ℕ} (hL : 0 < L) (hs : 64*L ≤ n) :
    let N := n/16
    let M := Nat.sqrt ((N/L)^3)
    L ≤ N ∧ 2 ≤ M ∧ n ≤ 32*N ∧ n^3 ≤ 1048576 * L^3 * M^2 := by
  let N := n/16
  let k := N/L
  let M := Nat.sqrt (k^3)
  have hN : 2*L ≤ N := by unfold N; omega
  have hn : n ≤ 32*N := by unfold N; omega
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le hL).mpr hN
  have hm : 2 ≤ M :=
    Nat.le_sqrt'.mpr ((by decide : 2^2 ≤ 2^3).trans (Nat.pow_le_pow_left hk _))
  have hq : N ≤ 2 * (L*k) := by
    have h1 : L*k + N % L = N := Nat.div_add_mod N L
    have h2 := Nat.mod_lt N hL
    have h3 : L ≤ L*k := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hb : k^3 ≤ (2*M)^2 := (Nat.lt_succ_sqrt' (k^3)).le.trans
    (Nat.pow_le_pow_left (show M.succ ≤ 2*M by omega) 2)
  refine ⟨by change L ≤ N; omega,hm,hn,?_⟩
  calc
    n^3 ≤ (64 * (L*k))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 262144 * L^3 * k^3 := by ring
    _ ≤ 262144 * L^3 * (2*M)^2 := Nat.mul_le_mul_left _ hb
    _ = 1048576 * L^3 * M^2 := by ring

private theorem delta_power {L : ℝ} (hL : 1 ≤ L) (m : ℕ) (p : ℝ) :
    (1/L^m)^p = L^(-(m:ℝ)*p) := by
  have h := zero_le_one.trans hL
  rw [one_div,inv_rpow (pow_nonneg h _),← rpow_natCast_mul h,← rpow_neg h,neg_mul]

private theorem delta_log {L : ℝ} (hL : 1 ≤ L) (m : ℕ) :
    let δ := 1/L^m
    0 < δ ∧ δ ≤ 1 ∧ 0 ≤ log (2/δ) ∧ log (2/δ) ≤ ((m:ℝ)+1)*L := by
  have hp := zero_lt_one.trans_le hL
  have hδ : 0 < 1/L^m := by positivity
  have h1 : 1/L^m ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hL)
  have h2 := log_nonneg ((one_le_div hδ).mpr (h1.trans (by norm_num : (1:ℝ) ≤ 2)))
  refine ⟨hδ,h1,h2,?_⟩
  rw [div_div_eq_mul_div,div_one,log_mul (by norm_num) (by positivity),log_pow]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (Nat.cast_nonneg (α := ℝ) m),
    (Nat.cast_nonneg (α := ℝ) m)]

theorem delta_controls {L : ℝ} (hL : 1 ≤ L) (m : ℕ) (hm : m ≤ 1024) :
    let δ := 1/L^m
    0 < δ ∧ δ ≤ 1 ∧ 0 ≤ log (2/δ) ∧ log (2/δ) ≤ 1025*L ∧
      1/L ≤ δ^((1:ℝ)/(102400:ℕ)) ∧ 1/L ≤ δ^((2:ℝ)/(102400:ℕ)) ∧
      δ^(-(1:ℝ)/(102400:ℕ)) ≤ L ∧ δ^(-(4:ℝ)/(102400:ℕ)) ≤ L := by
  have hmR : (m:ℝ) ≤ 1024 := by exact_mod_cast hm
  obtain ⟨hp,h1,h2,hu⟩ := delta_log hL m
  refine ⟨hp,h1,h2,?_,?_,?_,?_,?_⟩
  · exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hmR]) (by linarith only [hL]))
  · rw [delta_power hL,one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num; linarith only [hmR])
  · rw [delta_power hL,one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num; linarith only [hmR])
  · rw [delta_power hL]
    exact (rpow_le_rpow_of_exponent_le hL (by norm_num; linarith only [hmR] : -(m:ℝ) * (-1/(102400:ℕ)) ≤ 1)).trans_eq
      (rpow_one L)
  · rw [delta_power hL]
    exact (rpow_le_rpow_of_exponent_le hL (by norm_num; linarith only [hmR] : -(m:ℝ) * (-4/(102400:ℕ)) ≤ 1)).trans_eq
      (rpow_one L)

end SharpTour
