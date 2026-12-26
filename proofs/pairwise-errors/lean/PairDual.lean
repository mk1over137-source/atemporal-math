/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairRegion

/-!
# Complements

Let `H` be the optimal dual matrix of the weighted states `A i`. The complements `H - A i` have the
same differences as the `A i`. So every upper bound for the least error, applied to the complements,
gives another upper bound for the least error of the `A i`. For the bound `u / (1 + u)` the result is
better than `u / (1 + u)` when the error is larger than `1 - 2 / N`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜] {A : ι → Matrix d d 𝕜}

/-- The pair error of two complements. -/
lemma pairError_compl {P Q H : Matrix d d 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hP' : (H - P).PosSemidef) (hQ' : (H - Q).PosSemidef) :
    pairError (H - P) (H - Q) = rtr H - rtr P - rtr Q + pairError P Q := by
  have h (M : Matrix d d 𝕜) : testError (H - P) (H - Q) M =
      rtr H - rtr P - rtr Q + testError P Q (1 - M) := by
    simp only [testError, sub_sub_cancel, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, rtr_sub]
    ring
  have hM' {M : Matrix d d 𝕜} (hM : IsTest M) : IsTest (1 - M) := ⟨hM.2, by simpa using hM.1⟩
  refine le_antisymm ?_ (le_pairError fun M hM => ?_)
  · rw [← sub_le_iff_le_add']
    refine le_pairError fun M hM => ?_
    have h1 := pairError_le hP' hQ' (hM' hM)
    rw [h, sub_sub_cancel] at h1
    linarith
  · rw [h]
    linarith [pairError_le hP hQ (hM' hM)]

variable [LinearOrder ι]

/-- Weak duality: the trace of a matrix above all weighted states bounds the success probability. -/
lemma le_optError_of_dual [Nonempty ι] {H : Matrix d d 𝕜} (hH : ∀ i, (H - A i).PosSemidef) :
    ∑ i, rtr (A i) - rtr H ≤ optError A := by
  refine le_optError fun E hE => ?_
  have h1 := sum_le_sum fun i (_ : i ∈ univ) => rtr_mul_nonneg (hH i) (hE.posSemidef i)
  have h2 : ∑ i, rtr (H * E i) = rtr H := by
    rw [← rtr_sum, ← mul_sum, hE.sum_eq_one, Matrix.mul_one]
  simp only [sum_const_zero, Matrix.sub_mul, rtr_sub, sum_sub_distrib, h2] at h1
  simp only [measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib]
  linarith

/-- **Complements.** Weighted states of total trace one with least error `e` have complements with
total trace `t = N (1 - e) - 1`, pair sum `p + (N - 1) (t - 1) / 2` and least error at least
`t - (1 - e)`. -/
theorem exists_compl [Nonempty ι] (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1) :
    ∃ B : ι → Matrix d d 𝕜, (∀ i, (B i).PosSemidef) ∧
      ∑ i, rtr (B i) = Fintype.card ι * (1 - optError A) - 1 ∧
      pairSum B = pairSum A +
        (Fintype.card ι - 1) * (Fintype.card ι * (1 - optError A) - 2) / 2 ∧
      Fintype.card ι * (1 - optError A) - 1 - (1 - optError A) ≤ optError B := by
  obtain ⟨H, hH, hHt⟩ := exists_dual hA
  rw [h1] at hHt
  have h2 : ∑ i, rtr (H - A i) = Fintype.card ι * (1 - optError A) - 1 := by
    rw [← hHt]; simp only [rtr_sub, sum_sub_distrib, h1, sum_const, card_univ, nsmul_eq_mul]
  refine ⟨fun i => H - A i, hH, h2, ?_, ?_⟩
  · have h3 := sum_pairs_symm fun i _ => rtr (A i)
    have h4 : ∑ _p ∈ pairs ι, rtr H = rtr H * (Fintype.card ι * (Fintype.card ι - 1) / 2) := by
      rw [← sum_pairs_one, mul_sum, mul_one]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, h1] at h3
    simp only [pairSum, pairError_compl (hA _) (hA _) (hH _) (hH _), sub_sub, sum_add_distrib,
      sum_sub_distrib] at h3 ⊢
    rw [h3, h4, hHt]
    ring
  · have h5 := le_optError_of_dual (A := fun i => H - A i) (H := H) fun i => by
      rw [sub_sub_cancel]; exact hA i
    rwa [h2, hHt] at h5

/-- The bound for the least error that follows from `u / (1 + u)` for the complements. -/
noncomputable def dualBound (N p : ℝ) : ℝ :=
  1 - ((√(N - 1) * (1 - 2 * p / (N - 1)) +
    √((N - 1) * (1 - 2 * p / (N - 1)) ^ 2 + 4 * N)) / (2 * N)) ^ 2

/-- The scalar step from the bound for the complements. -/
lemma dual_step {n p q t s b : ℝ} (hn : 0 < n) (ht : 0 < t) (hs : (n + 1) * s = t + 1)
    (hq : q = p + n * (t - 1) / 2) (hq0 : 0 ≤ q) (hqt : q ≤ t * n / 2) (hb : t - s ≤ b)
    (h : t⁻¹ * b ≤ tradeoff n (t⁻¹ * q)) : n * s * (1 - 2 * p / n) ^ 2 ≤ t ^ 2 := by
  have hu : 0 ≤ 4 * (t⁻¹ * q) * (1 - t⁻¹ * q / n) := by
    refine mul_nonneg (by positivity) ?_
    rw [sub_nonneg, div_le_one hn, inv_mul_le_iff₀ ht]
    nlinarith
  have h2 : 1 + 4 * (t⁻¹ * q) * (1 - t⁻¹ * q / n) =
      (n + 1) - n * (1 - 2 * p / n) ^ 2 / t ^ 2 := by
    rw [hq]; field_simp; ring
  rw [tradeoff, le_div_iff₀ (by linarith)] at h
  have h3 : t ≤ s * (1 + 4 * (t⁻¹ * q) * (1 - t⁻¹ * q / n)) := by
    have h4 := mul_le_mul_of_nonneg_right hb
      (by linarith : 0 ≤ 1 + 4 * (t⁻¹ * q) * (1 - t⁻¹ * q / n))
    have h5 := mul_le_mul_of_nonneg_left h ht.le
    rw [← mul_assoc, mul_inv_cancel_left₀ ht.ne'] at h5
    linarith
  rw [h2, mul_sub, mul_comm s, hs, ← mul_div_assoc] at h3
  have h6 : s * (n * (1 - 2 * p / n) ^ 2) / t ^ 2 ≤ 1 := by linarith
  rw [div_le_one (by positivity)] at h6
  linarith

/-- **Bound from the complements.** It improves the bound `u / (1 + u)` when the least error is
larger than `1 - 2 / N`. -/
theorem optError_le_dualBound (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    optError A ≤ dualBound (Fintype.card ι) (pairSum A) := by
  obtain ⟨_, _⟩ := nonempty_of_sum_rtr h1
  have hN : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  obtain ⟨B, hB, hB1, hB2, hB3⟩ := exists_compl hA h1
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set s := 1 - optError A with hs
  set t := N * s - 1 with ht
  have hn : 0 < N - 1 := by linarith
  have ht0 : 0 ≤ t := hB1 ▸ sum_nonneg fun i _ => rtr_nonneg (hB i)
  have hθ : 0 ≤ 1 - 2 * pairSum A / (N - 1) := by
    rw [sub_nonneg, div_le_one hn]; linarith [pairSum_le hA h1]
  -- the inequality `(N - 1) s θ² ≤ t²`
  have key : (N - 1) * s * (1 - 2 * pairSum A / (N - 1)) ^ 2 ≤ t ^ 2 := by
    rcases ht0.eq_or_lt with h0 | h0
    · have h2 := pairSum_nonneg hB
      have h3 : 1 - 2 * pairSum A / (N - 1) = 0 := by
        refine le_antisymm ?_ hθ
        rw [sub_nonpos, one_le_div hn]
        nlinarith
      rw [h3, zero_pow two_ne_zero, mul_zero]; positivity
    · have hB' (i : ι) : (t⁻¹ • B i).PosSemidef := (hB i).smul (by positivity)
      have hB1' : ∑ i, rtr (t⁻¹ • B i) = 1 := by
        simp only [rtr_smul, ← mul_sum, hB1]; exact inv_mul_cancel₀ h0.ne'
      have hpB : pairSum (fun i => t⁻¹ • B i) = t⁻¹ * pairSum B := by
        simp only [pairSum, pairError_smul (inv_nonneg.mpr ht0), mul_sum]
      have h3 := optError_le_tradeoff hι hB' hB1'
      have h4 := pairSum_le hB' hB1'
      rw [hpB, inv_mul_le_iff₀ h0] at h4
      rw [optError_smul (inv_nonneg.mpr ht0), hpB] at h3
      exact dual_step hn h0 (by ring) (by rw [hB2]; ring) (pairSum_nonneg hB) (by linarith) hB3 h3
  -- the quadratic inequality for the square root of `s`
  have hs0 : 0 < s := by nlinarith
  set a := √(N - 1) * (1 - 2 * pairSum A / (N - 1)) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha2 : (N - 1) * (1 - 2 * pairSum A / (N - 1)) ^ 2 = a ^ 2 := by
    rw [ha, mul_pow, Real.sq_sqrt hn.le]
  have hr := Real.sq_sqrt hs0.le
  have hr0 := Real.sqrt_pos.mpr hs0
  have h5 : a * √s ≤ t := by
    refine le_of_sq_le_sq ?_ ht0
    rw [mul_pow, hr, ← ha2]; linarith
  have h6 := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 * N by positivity)
  have h7 : (a + √(a ^ 2 + 4 * N)) / (2 * N) ≤ √s := by
    rw [div_le_iff₀ (by linarith)]
    have h8 : √(a ^ 2 + 4 * N) ≤ 2 * N * √s - a := by
      refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
      · nlinarith
      · have h9 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 4 * N)
        have h10 : (2 * N * √s - a) ^ 2 = 4 * N * (N * √s ^ 2) - 4 * N * (a * √s) + a ^ 2 := by ring
        rw [h10, hr]
        linarith
    linarith
  rw [dualBound, ha2]
  have h9 := pow_le_pow_left₀ (by positivity) h7 2
  rw [hr] at h9
  linarith

end PairErrors
