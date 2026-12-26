/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairHelstrom
import PairOptimal

/-!
# The quadratic bound

For three equally likely states Weiner bounded the least error by a quadratic function of the sum of
the pair errors. His proof works for every number of states and all prior probabilities. We prove
the bound for the pretty good measurement and for `1 - (tr T)²`, `T = √(∑ A i ^ 2)`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

/-- The bound `1 - 1 / N - 2 (N - 1) θ² / N²` with `θ = 1 - 2 p / (N - 1)`. -/
noncomputable def quadBound (N p : ℝ) : ℝ :=
  1 - 1 / N - 2 * (N - 1) / N ^ 2 * (1 - 2 * p / (N - 1)) ^ 2

section tests

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The square of `2 M - 1` is at most one for a test `M`. -/
lemma rtr_mul_sq_test_le {S M : Matrix d d 𝕜} (hS : S.PosSemidef) (hM : IsTest M) :
    rtr (S * ((M + M - 1) * (M + M - 1))) ≤ rtr S := by
  have h : (M * (1 - M) * M + (1 - M) * M * (1 - M)).PosSemidef := by
    have h1 := hM.2.mul_mul_conjTranspose_same M
    have h2 := hM.1.mul_mul_conjTranspose_same (1 - M)
    rw [hM.1.isHermitian.eq] at h1
    rw [hM.2.isHermitian.eq] at h2
    exact h1.add h2
  have h3 := rtr_mul_nonneg hS h
  have h4 : S * ((M + M - 1) * (M + M - 1)) = S -
      (4 : ℝ) • (S * (M * (1 - M) * M + (1 - M) * M * (1 - M))) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Nat.cast_smul_eq_nsmul]
    noncomm_ring
  rw [h4, rtr_sub, rtr_smul]
  linarith

lemma rtr_sub_mul_test (A B M : Matrix d d 𝕜) :
    rtr ((A - B) * (M + M - 1)) = rtr A + rtr B - 2 * testError A B M := by
  simp only [testError, sub_sub_cancel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_one, rtr_sub, rtr_add]
  ring

end tests

section pair

variable {ι d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜] {A : ι → Matrix d d 𝕜}

/-- One pair, for the pretty good measurement. -/
lemma pair_invSqrt (hA : ∀ i, (A i).PosSemidef) (i j : ι) (x : ℝ) :
    2 * x * (rtr (A i) + rtr (A j) - 2 * pairError (A i) (A j)) ≤
      rtr ((A i - A j) * invSqrt (∑ i, A i) * (A i - A j) * invSqrt (∑ i, A i)) +
        x ^ 2 * rtr (∑ i, A i) := by
  have hS : (∑ i, A i).PosSemidef := posSemidef_sum _ fun i _ => hA i
  obtain ⟨M, hM, hopt⟩ := (pairError_eq (hA i) (hA j)).2
  have hi := mul_proj_invSqrt hA i
  have hj := mul_proj_invSqrt hA j
  obtain ⟨hPs, -, -, -⟩ := proj_support hS
  obtain ⟨hR, P, hP, -, hPS, -⟩ := invSqrt_spec hS
  have hRS := invSqrt_comm hS
  rw [hP] at hi hj hPs
  rw [← hopt, ← rtr_sub_mul_test]
  set S := ∑ i, A i
  set R := invSqrt S
  set D := M + M - 1 with hD
  have hDH : Dᴴ = D := by simp [hD, hM.1.isHermitian.eq]
  have hPH : Pᴴ = P := hPs.isSelfAdjoint
  have hΔH : (A i - A j)ᴴ = A i - A j := by
    rw [conjTranspose_sub, (hA i).isHermitian.eq, (hA j).isHermitian.eq]
  have hΔP : (A i - A j) * P = A i - A j := by rw [Matrix.sub_mul, hi, hj]
  have hPΔ : P * (A i - A j) = A i - A j := by
    have := congrArg conjTranspose hΔP
    rwa [conjTranspose_mul, hPH, hΔH] at this
  set Δ := A i - A j
  -- `H` is the square root of `S`
  set H := S * R with hH
  have hHH : Hᴴ = H := by rw [hH, conjTranspose_mul, hR.isHermitian.eq, hS.isHermitian.eq, hRS]
  have hRH : R * H = P := by rw [hH, ← Matrix.mul_assoc, hP]
  have hHR : H * R = P := by rw [← hRS, hP]
  have hPH' : P * H = H := by rw [hH, ← Matrix.mul_assoc, hPS]
  have hSP : S * P = S := by
    have := congrArg conjTranspose hPS
    rwa [conjTranspose_mul, hPH, hS.isHermitian.eq] at this
  have hH2 : H * H = S := by rw [hH, Matrix.mul_assoc, ← Matrix.mul_assoc R S R, hP, hSP]
  have hX : (Δ - x • (H * D * H))ᴴ = Δ - x • (H * D * H) := by
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, hΔH, hHH, hDH, star_trivial,
      Matrix.mul_assoc]
  have h0 := rtr_mul_nonneg (hR.mul_mul_conjTranspose_same (Δ - x • (H * D * H))) hR
  rw [hX] at h0
  have e1 : rtr (Δ * R * (H * D * H) * R) = rtr (Δ * D) := by
    rw [show Δ * R * (H * D * H) * R = Δ * (R * H) * D * (H * R) by simp only [Matrix.mul_assoc],
      hRH, hHR, hΔP, rtr_mul_comm, ← Matrix.mul_assoc, hPΔ]
  have e2 : rtr (H * D * H * R * Δ * R) = rtr (Δ * D) := by
    rw [show H * D * H * R * Δ * R = H * D * (H * R * Δ * R) by simp only [Matrix.mul_assoc], hHR,
      hPΔ, rtr_mul_comm, show Δ * R * (H * D) = Δ * (R * H) * D by simp only [Matrix.mul_assoc], hRH,
      hΔP]
  have e3 : rtr (H * D * H * R * (H * D * H) * R) = rtr (H * D * (H * D)) := by
    rw [show H * D * H * R * (H * D * H) * R = H * D * ((H * R) * H * (D * (H * R))) by
      simp only [Matrix.mul_assoc], hHR, hPH', ← Matrix.mul_assoc, ← Matrix.mul_assoc, rtr_mul_comm]
    simp only [← Matrix.mul_assoc]
    rw [hPH']
  have h1 : rtr (H * D * (H * D)) ≤ rtr S := by
    refine le_trans ?_ (rtr_mul_sq_test_le hS hM)
    have h2 := nsq_nonneg (D * H - H * D)
    rw [nsq] at h2
    simp only [conjTranspose_sub, conjTranspose_mul, hHH, hDH, Matrix.sub_mul, Matrix.mul_sub,
      rtr_sub] at h2
    have a1 : rtr (H * D * (D * H)) = rtr (S * (D * D)) := by
      rw [← hH2, ← Matrix.mul_assoc, rtr_mul_comm]
      simp only [Matrix.mul_assoc]
    have a2 : rtr (D * H * (H * D)) = rtr (S * (D * D)) := by
      rw [← hH2, rtr_mul_comm, ← Matrix.mul_assoc, rtr_mul_comm]
      simp only [Matrix.mul_assoc]
    have a3 : rtr (D * H * (D * H)) = rtr (H * D * (H * D)) := by
      rw [Matrix.mul_assoc, rtr_mul_comm]
      simp only [Matrix.mul_assoc]
    linarith
  have h2 : rtr ((Δ - x • (H * D * H)) * R * (Δ - x • (H * D * H)) * R) = rtr (Δ * R * Δ * R) -
      x * rtr (Δ * R * (H * D * H) * R) - x * rtr (H * D * H * R * Δ * R) +
        x ^ 2 * rtr (H * D * H * R * (H * D * H) * R) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, rtr_sub, rtr_smul]
    ring
  rw [h2, e1, e2, e3] at h0
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]

/-- One pair, for the square root of the sum of the squares. -/
lemma pair_rootSq (hA : ∀ i, (A i).PosSemidef) (i j : ι) (x : ℝ) :
    2 * x * (rtr (A i) + rtr (A j) - 2 * pairError (A i) (A j)) ≤
      rtr ((A i - A j) * suppInv (rootSq A) * (A i - A j)) + x ^ 2 * rtr (rootSq A) := by
  have hT : (rootSq A).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  obtain ⟨M, hM, hopt⟩ := (pairError_eq (hA i) (hA j)).2
  have hi := mul_proj_rootSq hA i
  have hj := mul_proj_rootSq hA j
  obtain ⟨hR, -⟩ := suppInv_spec hT
  obtain ⟨p1, -, p3, -⟩ := suppInv_penrose hT.isHermitian
  rw [← hopt, ← rtr_sub_mul_test]
  set T := rootSq A
  set R := suppInv T
  set D := M + M - 1 with hD
  have hDH : Dᴴ = D := by simp [hD, hM.1.isHermitian.eq]
  have hRT : R * T = T * R := by
    have := p3.eq
    rwa [conjTranspose_mul, hR.isHermitian.eq, hT.isHermitian.eq] at this
  have hΔH : (A i - A j)ᴴ = A i - A j := by
    rw [conjTranspose_sub, (hA i).isHermitian.eq, (hA j).isHermitian.eq]
  have hΔP : (A i - A j) * (T * R) = A i - A j := by rw [Matrix.sub_mul, hi, hj]
  set Δ := A i - A j
  have hPΔ : T * R * Δ = Δ := by
    have := congrArg conjTranspose hΔP
    rwa [conjTranspose_mul, p3.eq, hΔH] at this
  have h0 := rtr_nonneg (hR.mul_mul_conjTranspose_same (Δ - x • (D * T)))
  have hX : (Δ - x • (D * T))ᴴ = Δ - x • (T * D) := by
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, hΔH, hT.isHermitian.eq, hDH,
      star_trivial]
  have e1 : rtr (Δ * R * (T * D)) = rtr (Δ * D) := by
    rw [show Δ * R * (T * D) = Δ * (R * T) * D by simp only [Matrix.mul_assoc], hRT, hΔP]
  have e2 : rtr (D * T * R * Δ) = rtr (Δ * D) := by
    rw [show D * T * R * Δ = D * (T * R * Δ) by simp only [Matrix.mul_assoc], hPΔ, rtr_mul_comm]
  have e3 : rtr (D * T * R * (T * D)) = rtr (T * (D * D)) := by
    rw [show D * T * R * (T * D) = D * (T * R * T * D) by simp only [Matrix.mul_assoc], p1,
      rtr_mul_comm, Matrix.mul_assoc]
  have h2 : rtr ((Δ - x • (D * T)) * R * (Δ - x • (T * D))) = rtr (Δ * R * Δ) -
      x * rtr (Δ * R * (T * D)) - x * rtr (D * T * R * Δ) + x ^ 2 * rtr (D * T * R * (T * D)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, rtr_sub, rtr_smul]
    ring
  rw [hX, h2, e1, e2, e3] at h0
  linarith [mul_le_mul_of_nonneg_left (rtr_mul_sq_test_le hT hM) (sq_nonneg x)]

end pair

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {A : ι → Matrix d d 𝕜}

/-- The sum over the pairs. -/
lemma sum_pair_quad {Q : ι → ι → ℝ} {c x : ℝ} (h1 : ∑ i, rtr (A i) = 1)
    (h : ∀ i j, 2 * x * (rtr (A i) + rtr (A j) - 2 * pairError (A i) (A j)) ≤
      Q i i + Q j j - (Q i j + Q j i) + x ^ 2 * c) :
    2 * x * (Fintype.card ι - 1 - 2 * pairSum A) ≤ Fintype.card ι * ∑ i, Q i i - ∑ i, ∑ j, Q i j +
      x ^ 2 * c * (Fintype.card ι * (Fintype.card ι - 1) / 2) := by
  have h2 := sum_le_sum fun p (_ : p ∈ pairs ι) => h p.1 p.2
  have s1 := sum_pairs_symm fun i _ => rtr (A i)
  have s2 := sum_pairs_symm fun i _ => Q i i
  have s3 := sum_pairs_symm Q
  have s4 : ∑ _p ∈ pairs ι, x ^ 2 * c = x ^ 2 * c * (Fintype.card ι * (Fintype.card ι - 1) / 2) := by
    rw [← sum_pairs_one, mul_sum, mul_one]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, h1] at s1 s2
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, s1, sum_add_distrib, sum_sub_distrib, s2, s3, s4] at h2
  rw [pairSum]
  linarith

/-- The choice of the free number in `sum_pair_quad`. -/
lemma quad_step {N p t : ℝ} (hN : 1 < N)
    (h : ∀ x : ℝ, 2 * x * (N - 1 - 2 * p) ≤ N * t - 1 + x ^ 2 * (N * (N - 1) / 2)) :
    1 - t ≤ quadBound N p := by
  have h1 : 0 < N - 1 := by linarith
  have h2 := h (2 * (N - 1 - 2 * p) / (N * (N - 1)))
  have h3 : 2 * (2 * (N - 1 - 2 * p) / (N * (N - 1))) * (N - 1 - 2 * p) -
      (2 * (N - 1 - 2 * p) / (N * (N - 1))) ^ 2 * (N * (N - 1) / 2) =
        N * (2 * (N - 1) / N ^ 2 * (1 - 2 * p / (N - 1)) ^ 2) := by
    field_simp; ring
  have h4 : N * (1 / N + 2 * (N - 1) / N ^ 2 * (1 - 2 * p / (N - 1)) ^ 2) ≤ N * t := by
    rw [mul_add, mul_one_div_cancel (by linarith)]; linarith
  rw [quadBound]
  linarith [le_of_mul_le_mul_left h4 (by linarith)]

/-- **Quadratic bound for the pretty good measurement.** -/
theorem prettyGood_le_quadBound (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    measError A (prettyGood A) ≤ quadBound (Fintype.card ι) (pairSum A) := by
  have hS : (∑ i, A i).PosSemidef := posSemidef_sum _ fun i _ => hA i
  obtain ⟨-, P, hP, -, hPS, -⟩ := invSqrt_spec hS
  have h2 (i : ι) : rtr (A i * invSqrt (∑ i, A i) * A i * invSqrt (∑ i, A i)) =
      rtr (A i) - rtr (A i * (1 - prettyGood A i)) := by
    rw [prettyGood, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sub_sub_cancel]
    simp only [Matrix.mul_assoc]
  have h3 : ∑ i, ∑ j, rtr (A i * invSqrt (∑ i, A i) * A j * invSqrt (∑ i, A i)) = 1 := by
    simp only [← rtr_sum, ← sum_mul, ← mul_sum]
    rw [show ∀ S R : Matrix d d 𝕜, S * R * S * R = S * (R * S * R) by
      intro S R; simp only [Matrix.mul_assoc], hP, rtr_mul_comm, hPS, rtr_sum, h1]
  suffices h : 1 - (1 - measError A (prettyGood A)) ≤ quadBound (Fintype.card ι) (pairSum A) by
    rwa [sub_sub_cancel] at h
  refine quad_step (by exact_mod_cast hι) fun x => ?_
  have h4 := sum_pair_quad (Q := fun i j => rtr (A i * invSqrt (∑ i, A i) * A j *
    invSqrt (∑ i, A i))) (c := 1) (x := x) h1 fun i j => by
      have h5 := pair_invSqrt hA i j x
      simp only [Matrix.sub_mul, Matrix.mul_sub, rtr_sub, rtr_sum, h1] at h5
      linarith
  simp only [h2, h3, sum_sub_distrib, h1, mul_one] at h4
  exact h4

/-- **Quadratic bound for `1 - (tr T)²`.** For three equally likely states this is due to Weiner. -/
theorem one_sub_sq_rtr_rootSq_le_quadBound (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    1 - rtr (rootSq A) ^ 2 ≤ quadBound (Fintype.card ι) (pairSum A) := by
  have hT : (rootSq A).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hTT : rootSq A * rootSq A = ∑ i, A i * A i :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_sum _ fun i _ => by
      have := posSemidef_conjTranspose_mul_self (A i)
      rwa [(hA i).isHermitian.eq] at this).nonneg
  obtain ⟨hR, hRT⟩ := suppInv_spec hT
  set T := rootSq A with hTdef
  set R := suppInv T with hRdef
  have h2 : ∑ i, rtr (A i * R * A i) = rtr T := by
    simp only [show ∀ i, rtr (A i * R * A i) = rtr (R * (A i * A i)) from fun i => by
      rw [Matrix.mul_assoc, rtr_mul_comm, Matrix.mul_assoc], ← rtr_sum, ← mul_sum, ← hTT, hRT]
  set q := ∑ i, ∑ j, rtr (A i * R * A j) with hq
  have h3 (x : ℝ) : 2 * x * (Fintype.card ι - 1 - 2 * pairSum A) ≤ Fintype.card ι * rtr T - q +
      x ^ 2 * rtr T * (Fintype.card ι * (Fintype.card ι - 1) / 2) := by
    have h4 := sum_pair_quad (Q := fun i j => rtr (A i * R * A j)) (c := rtr T) (x := x) h1
      fun i j => by
        have h5 := pair_rootSq hA i j x
        simp only [Matrix.sub_mul, Matrix.mul_sub, rtr_sub] at h5
        linarith
    rwa [h2] at h4
  -- the Cauchy-Schwarz inequality `1 ≤ tr T * tr (S T⁻¹ S)`
  have h4 (c : ℝ) : 0 ≤ q - 2 * c + c ^ 2 * rtr T := by
    obtain ⟨p1, -, p3, -⟩ := suppInv_penrose hT.isHermitian
    have hS : (∑ i, A i)ᴴ = ∑ i, A i := (posSemidef_sum _ fun i _ => hA i).isHermitian.eq
    have e1 : (∑ i, A i) * (T * R) = ∑ i, A i := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => mul_proj_rootSq hA i
    have e2 : T * R * ∑ i, A i = ∑ i, A i := by
      have := congrArg conjTranspose e1
      rwa [conjTranspose_mul, p3.eq, hS] at this
    have e3 : q = rtr ((∑ i, A i) * R * ∑ i, A i) := by
      simp only [hq, ← rtr_sum, ← sum_mul, ← mul_sum]
    have h5 := rtr_nonneg (hR.mul_mul_conjTranspose_same (∑ i, A i - c • T))
    simp only [conjTranspose_sub, conjTranspose_smul, hS, hT.isHermitian.eq, star_trivial,
      Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, rtr_sub, rtr_smul, e2] at h5
    have e4 : rtr ((∑ i, A i) * R * T) = 1 := by
      have hRT' : R * T = T * R := by
        have := p3.eq
        rwa [conjTranspose_mul, hR.isHermitian.eq, hT.isHermitian.eq] at this
      rw [Matrix.mul_assoc, hRT', e1, rtr_sum, h1]
    rw [← e3, p1, e4, rtr_sum, h1] at h5
    linarith
  have ht : 0 < rtr T := by
    refine lt_of_le_of_ne (rtr_nonneg hT) fun h => ?_
    have h5 := h4 (q / 2 + 1)
    rw [← h] at h5
    linarith
  refine quad_step (by exact_mod_cast hι) fun x => ?_
  have h5 := mul_le_mul_of_nonneg_left (h3 (x / rtr T)) ht.le
  have h6 := mul_nonneg ht.le (h4 (1 / rtr T))
  have e1 : rtr T * (2 * (x / rtr T) * (Fintype.card ι - 1 - 2 * pairSum A)) =
      2 * x * (Fintype.card ι - 1 - 2 * pairSum A) := by field_simp
  have e2 : rtr T * (Fintype.card ι * rtr T - q + (x / rtr T) ^ 2 * rtr T *
      (Fintype.card ι * (Fintype.card ι - 1) / 2)) = Fintype.card ι * rtr T ^ 2 - rtr T * q +
        x ^ 2 * (Fintype.card ι * (Fintype.card ι - 1) / 2) := by field_simp
  have e3 : rtr T * (q - 2 * (1 / rtr T) + (1 / rtr T) ^ 2 * rtr T) = rtr T * q - 1 := by
    field_simp; ring
  linarith

end PairErrors
