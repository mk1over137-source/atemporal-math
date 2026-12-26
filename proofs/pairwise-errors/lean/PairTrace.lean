/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairBasic

/-!
# The real part of the trace

Linearity, cyclicity and the Cauchy-Schwarz inequality, and the inequality for one pair.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

omit [DecidableEq d] in
@[simp] lemma rtr_add (X Y : Matrix d d 𝕜) : rtr (X + Y) = rtr X + rtr Y := by simp [rtr]
omit [DecidableEq d] in
@[simp] lemma rtr_sub (X Y : Matrix d d 𝕜) : rtr (X - Y) = rtr X - rtr Y := by simp [rtr]
omit [DecidableEq d] in
@[simp] lemma rtr_neg (X : Matrix d d 𝕜) : rtr (-X) = -rtr X := by simp [rtr]
omit [DecidableEq d] in
@[simp] lemma rtr_zero : rtr (0 : Matrix d d 𝕜) = 0 := by simp [rtr]
omit [DecidableEq d] in
@[simp] lemma rtr_smul (c : ℝ) (X : Matrix d d 𝕜) : rtr (c • X) = c * rtr X := by
  simp [rtr, RCLike.smul_re]
omit [DecidableEq d] in
@[simp] lemma rtr_sum {κ : Type*} (s : Finset κ) (X : κ → Matrix d d 𝕜) :
    rtr (∑ i ∈ s, X i) = ∑ i ∈ s, rtr (X i) := by simp [rtr, trace_sum]
omit [DecidableEq d] in
lemma rtr_mul_comm (X Y : Matrix d d 𝕜) : rtr (X * Y) = rtr (Y * X) := by
  simp [rtr, trace_mul_comm X Y]
omit [DecidableEq d] in
lemma rtr_conjTranspose (X : Matrix d d 𝕜) : rtr Xᴴ = rtr X := by
  simp [rtr, trace_conjTranspose]
omit [DecidableEq d] in
lemma rtr_nonneg {X : Matrix d d 𝕜} (h : X.PosSemidef) : 0 ≤ rtr X :=
  (RCLike.nonneg_iff.mp h.trace_nonneg).1

/-- Squared Frobenius norm. -/
noncomputable def nsq (X : Matrix d d 𝕜) : ℝ := rtr (Xᴴ * X)

omit [DecidableEq d] in
lemma nsq_nonneg (X : Matrix d d 𝕜) : 0 ≤ nsq X := rtr_nonneg (posSemidef_conjTranspose_mul_self X)
omit [DecidableEq d] in
lemma nsq_comm (X : Matrix d d 𝕜) : nsq X = rtr (X * Xᴴ) := rtr_mul_comm _ _
omit [DecidableEq d] in
lemma nsq_conjTranspose (X : Matrix d d 𝕜) : nsq Xᴴ = nsq X := by
  rw [nsq_comm X, nsq, conjTranspose_conjTranspose]

lemma nsq_sub_smul (r s : ℝ) (X Y : Matrix d d 𝕜) :
    nsq (r • X - s • Y) = r ^ 2 * nsq X + s ^ 2 * nsq Y - 2 * (r * s) * rtr (Xᴴ * Y) := by
  have h : rtr (Yᴴ * X) = rtr (Xᴴ * Y) := by
    rw [← rtr_conjTranspose (Yᴴ * X), conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [nsq, conjTranspose_sub, conjTranspose_smul, star_trivial, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, rtr_sub, rtr_smul, h]
  ring

/-- Cauchy–Schwarz for the Frobenius inner product. -/
lemma rtr_mul_sq_le (X Y : Matrix d d 𝕜) : rtr (Xᴴ * Y) ^ 2 ≤ nsq X * nsq Y := by
  have hX := nsq_nonneg X
  have hY := nsq_nonneg Y
  have h1 := nsq_nonneg (nsq Y • X - rtr (Xᴴ * Y) • Y)
  have h2 := nsq_nonneg (rtr (Xᴴ * Y) • X - nsq X • Y)
  have h3 := nsq_nonneg ((1 : ℝ) • X - rtr (Xᴴ * Y) • Y)
  rw [nsq_sub_smul] at h1 h2 h3
  rcases hY.eq_or_lt with h0 | h0
  · rw [← h0] at h3 ⊢
    have h4 := nsq_nonneg ((1 : ℝ) • X - ((nsq X + 1) * rtr (Xᴴ * Y)) • Y)
    rw [nsq_sub_smul, ← h0] at h4
    nlinarith [sq_nonneg (rtr (Xᴴ * Y))]
  · have : 0 ≤ nsq Y * (nsq X * nsq Y - rtr (Xᴴ * Y) ^ 2) := by nlinarith
    nlinarith [nonneg_of_mul_nonneg_right this h0]

/-- One half of the test inequality, a sum of two squares. -/
lemma half_test {a : ℝ} (ha : 0 < a) (X Y b : Matrix d d 𝕜) :
    2 * rtr (bᴴ * Xᴴ * Y) ≤ (1 + (1 - a) ^ 2 / (4 * a)) * nsq X + (1 - a) ^ 2 / (4 * a) * nsq Y
      + a * nsq (X * b) + a * nsq (Y * bᴴ) := by
  have h1 := nsq_nonneg (√a • (Y * bᴴ) - ((1 + a) / (2 * √a)) • X)
  have h2 := nsq_nonneg (√a • (X * b) - ((1 - a) / (2 * √a)) • Y)
  rw [nsq_sub_smul] at h1 h2
  have e1 : rtr ((Y * bᴴ)ᴴ * X) = rtr (bᴴ * Xᴴ * Y) := by
    rw [← rtr_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      rtr_mul_comm, ← Matrix.mul_assoc]
  have e2 : rtr ((X * b)ᴴ * Y) = rtr (bᴴ * Xᴴ * Y) := by rw [conjTranspose_mul]
  rw [e1] at h1
  rw [e2] at h2
  have hs : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hs0 : 0 < √a := Real.sqrt_pos.mpr ha
  have e3 : √a * ((1 + a) / (2 * √a)) = (1 + a) / 2 := by field_simp
  have e4 : √a * ((1 - a) / (2 * √a)) = (1 - a) / 2 := by field_simp
  have e5 : ((1 + a) / (2 * √a)) ^ 2 = 1 + (1 - a) ^ 2 / (4 * a) := by
    rw [div_pow, mul_pow, hs]; field_simp; ring
  have e6 : ((1 - a) / (2 * √a)) ^ 2 = (1 - a) ^ 2 / (4 * a) := by
    rw [div_pow, mul_pow, hs]; ring
  rw [e3, e5, hs] at h1
  rw [e4, e6, hs] at h2
  linarith

/-- The test inequality: a lower bound for the error of every test. -/
theorem test_lower {a : ℝ} (ha : 0 < a) (X Y b : Matrix d d 𝕜) {M : Matrix d d 𝕜}
    (hM : IsTest M) :
    2 * rtr (bᴴ * Xᴴ * Y) ≤ testError (X * Xᴴ) (Y * Yᴴ) M
      + (1 - a) ^ 2 / (4 * a) * (nsq X + nsq Y) + a * (nsq (X * b) + nsq (Y * bᴴ)) := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.1.nonneg
  obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.2.nonneg
  rw [star_eq_conjTranspose] at hR hQ
  have hsum : Qᴴ * Q + Rᴴ * R = 1 := by rw [← hR, ← hQ]; abel
  -- splitting a Frobenius product along `1 = (1 - M) + M`
  have split (U V : Matrix d d 𝕜) :
      rtr (Uᴴ * V) = rtr ((Q * U)ᴴ * (Q * V)) + rtr ((R * U)ᴴ * (R * V)) := by
    rw [← rtr_add]
    congr 1
    calc Uᴴ * V = Uᴴ * ((Qᴴ * Q + Rᴴ * R) * V) := by rw [hsum, Matrix.one_mul]
      _ = _ := by simp only [conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have hX : nsq X = nsq (Q * X) + nsq (R * X) := split X X
  have hY : nsq Y = nsq (Q * Y) + nsq (R * Y) := split Y Y
  have hXb : nsq (X * b) = nsq (Q * X * b) + nsq (R * X * b) := by
    simpa only [nsq, Matrix.mul_assoc] using split (X * b) (X * b)
  have hYb : nsq (Y * bᴴ) = nsq (Q * Y * bᴴ) + nsq (R * Y * bᴴ) := by
    simpa only [nsq, Matrix.mul_assoc] using split (Y * bᴴ) (Y * bᴴ)
  have hXY : rtr (bᴴ * Xᴴ * Y) = rtr (bᴴ * (Q * X)ᴴ * (Q * Y)) + rtr (bᴴ * (R * X)ᴴ * (R * Y)) := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using split (X * b) Y
  have h1 := half_test ha (Q * X) (Q * Y) b
  have h2 := half_test ha (R * Y) (R * X) bᴴ
  have h3 : rtr (bᴴᴴ * (R * Y)ᴴ * (R * X)) = rtr (bᴴ * (R * X)ᴴ * (R * Y)) := by
    rw [← rtr_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc, rtr_mul_comm, ← Matrix.mul_assoc]
  rw [h3, conjTranspose_conjTranspose] at h2
  have h4 : testError (X * Xᴴ) (Y * Yᴴ) M = nsq (Q * X) + nsq (R * Y) := by
    have e1 : rtr (X * Xᴴ * (1 - M)) = nsq (Q * X) := by
      rw [hQ, nsq, conjTranspose_mul, rtr_mul_comm, ← Matrix.mul_assoc, rtr_mul_comm]
      simp only [Matrix.mul_assoc]
    have e2 : rtr (Y * Yᴴ * (1 - (1 - M))) = nsq (R * Y) := by
      rw [sub_sub_cancel, hR, nsq, conjTranspose_mul, rtr_mul_comm, ← Matrix.mul_assoc,
        rtr_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [testError, e1, e2]
  rw [h4, hX, hY, hXb, hYb, hXY]
  linarith

end PairErrors
