/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairTrace

/-!
# The equation `R P + P R = 2 Q`

For `P` positive definite and `Q` positive semidefinite the solution `R` is positive semidefinite.
We prove the two trace inequalities that the pretty good measurement needs.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]

lemma rtr_mul_nonneg' {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ rtr (A * B) := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [star_eq_conjTranspose] at hR
  rw [hR, Matrix.mul_assoc, rtr_mul_comm]
  exact rtr_nonneg (hB.mul_mul_conjTranspose_same R)

omit [DecidableEq m] in
lemma nsq_eq_zero {X : Matrix m m 𝕜} (h : nsq X = 0) : X = 0 := by
  have h0 := (posSemidef_conjTranspose_mul_self X).trace_nonneg
  rw [← trace_conjTranspose_mul_self_eq_zero_iff]
  refine RCLike.ext (by simpa [nsq, rtr] using h) ?_
  simpa using (RCLike.nonneg_iff.mp h0).2

/-- For positive definite `P`, `tr (Rᴴ P R)` vanishes only at `R = 0`. -/
lemma eq_zero_of_rtr {P R : Matrix m m 𝕜} (hP : P.PosDef) (h : rtr (Rᴴ * P * R) = 0) : R = 0 := by
  obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hW
  have h1 : nsq (W * R) = 0 := by
    rw [← h, nsq, hW, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h2 : W * R = 0 := nsq_eq_zero h1
  have h3 : P * R = 0 := by rw [hW, Matrix.mul_assoc, h2, Matrix.mul_zero]
  have hu : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
  calc R = P⁻¹ * (P * R) := by rw [← Matrix.mul_assoc, nonsing_inv_mul P hu, Matrix.one_mul]
    _ = 0 := by rw [h3, Matrix.mul_zero]

/-- The equation `R P + P R = 2 Q` with `P` positive definite and `Q` positive semidefinite has a
positive semidefinite solution. -/
theorem exists_lyapunov {P Q : Matrix m m 𝕜} (hP : P.PosDef) (hQ : Q.PosSemidef) :
    ∃ R : Matrix m m 𝕜, R.PosSemidef ∧ R * P + P * R = (2 : ℝ) • Q := by
  let L : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜 :=
    LinearMap.mulRight 𝕜 P + LinearMap.mulLeft 𝕜 P
  have hL (R : Matrix m m 𝕜) : L R = R * P + P * R := by simp [L]
  have hPH : Pᴴ = P := hP.isHermitian.eq
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro R hR
    rw [hL] at hR
    have h1 : rtr (Rᴴ * (R * P + P * R)) = 0 := by rw [hR]; simp
    have h2 : 0 ≤ rtr (Rᴴ * (R * P)) := by
      rw [← Matrix.mul_assoc]
      exact rtr_mul_nonneg' (posSemidef_conjTranspose_mul_self R) hP.posSemidef
    have h3 : 0 ≤ rtr (Rᴴ * P * R) := rtr_nonneg (hP.posSemidef.conjTranspose_mul_mul_same R)
    rw [Matrix.mul_add, rtr_add, ← Matrix.mul_assoc Rᴴ P R] at h1
    exact eq_zero_of_rtr hP (by linarith)
  obtain ⟨R, hR⟩ := LinearMap.injective_iff_surjective.mp hinj ((2 : ℝ) • Q)
  have hRH : Rᴴ = R := by
    apply hinj
    have : L Rᴴ = (L R)ᴴ := by
      rw [hL, hL, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hPH, add_comm]
    rw [this, hR, conjTranspose_smul, star_trivial, hQ.isHermitian.eq]
  rw [hL] at hR
  refine ⟨R, ?_, hR⟩
  have hsa : IsSelfAdjoint R := hRH
  have e1 : R⁺ - R⁻ = R := CFC.posPart_sub_negPart R hsa
  have e2 : R⁻ * R⁺ = 0 := CFC.negPart_mul_posPart R
  have e2' : R⁺ * R⁻ = 0 := CFC.posPart_mul_negPart R
  have hneg : (R⁻).PosSemidef := (CFC.negPart_nonneg R).posSemidef
  have e3 : R⁻ * R = -(R⁻ * R⁻) := by nth_rw 2 [← e1]; rw [Matrix.mul_sub, e2, zero_sub]
  have e4 : R * R⁻ = -(R⁻ * R⁻) := by nth_rw 1 [← e1]; rw [Matrix.sub_mul, e2', zero_sub]
  have h1 : 0 ≤ rtr (R⁻ * ((2 : ℝ) • Q)) := by
    rw [mul_smul_comm, rtr_smul]
    exact mul_nonneg (by norm_num) (rtr_mul_nonneg' hneg hQ)
  have h2 : rtr (R⁻ * (R * P + P * R)) = -(2 * rtr ((R⁻)ᴴ * P * R⁻)) := by
    rw [Matrix.mul_add, rtr_add, ← Matrix.mul_assoc, e3, ← Matrix.mul_assoc,
      rtr_mul_comm (R⁻ * P) R, ← Matrix.mul_assoc, e4, Matrix.neg_mul, rtr_neg,
      hneg.isHermitian.eq, rtr_mul_comm (R⁻ * P) R⁻, ← Matrix.mul_assoc]
    ring
  have h3 : 0 ≤ rtr ((R⁻)ᴴ * P * R⁻) := rtr_nonneg (hP.posSemidef.conjTranspose_mul_mul_same R⁻)
  rw [← hR, h2] at h1
  have h4 : R⁻ = 0 := eq_zero_of_rtr hP (by linarith)
  rw [← e1, h4, sub_zero]
  exact (CFC.posPart_nonneg R).posSemidef

/-- The inequality behind the bound for the pretty good measurement. -/
theorem lyapunov_ineq {P Q R : Matrix m m 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosSemidef) (hL : R * P + P * R = (2 : ℝ) • Q) (h1 : rtr (Q * Q) = 1)
    (ha : 0 < rtr (Q * P)) :
    (1 + rtr (P * P * (R * R))) / 2 ≤ rtr (Q * P) * rtr (Q * Q * R) := by
  set a := rtr (Q * P) with hadef
  have hQ' : Q = (1 / 2 : ℝ) • (R * P + P * R) := by rw [hL, smul_smul]; norm_num
  have e0 : rtr (R * (P * P)) = a := by
    rw [hadef, hQ', smul_mul_assoc, rtr_smul, add_mul, rtr_add, rtr_mul_comm (P * R) P]
    have : rtr (P * (P * R)) = rtr (R * P * P) := by rw [← Matrix.mul_assoc, rtr_mul_comm, Matrix.mul_assoc]
    rw [this, Matrix.mul_assoc]; ring
  -- first square
  have hK (t : ℝ) : (R - t • (1 : Matrix m m 𝕜))ᴴ = R - t • 1 := by
    simp [hR.isHermitian.eq]
  have i1 : 0 ≤ rtr ((R - (1 / a) • 1) * Q * (R - (1 / a) • 1) * P) := by
    have := hQ.conjTranspose_mul_mul_same (R - (1 / a) • (1 : Matrix m m 𝕜))
    rw [hK] at this
    exact rtr_mul_nonneg' this hP
  have i2 : 0 ≤ rtr ((R - (1 / a) • 1) * R * (R - (1 / a) • 1) * (P * P)) := by
    have := hR.conjTranspose_mul_mul_same (R - (1 / a) • (1 : Matrix m m 𝕜))
    rw [hK] at this
    have hPP : (P * P).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self P
      rwa [hP.isHermitian.eq] at this
    exact rtr_mul_nonneg' this hPP
  have x1 : rtr ((R - (1 / a) • 1) * Q * (R - (1 / a) • 1) * P) =
      rtr (R * Q * R * P) - 1 / a * 2 + (1 / a) ^ 2 * a := by
    have : (R - (1 / a) • 1) * Q * (R - (1 / a) • 1) * P =
        R * Q * R * P - (1 / a) • (R * Q * P + Q * R * P) + (1 / a) ^ 2 • (Q * P) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
        smul_sub, smul_smul, smul_add]
      rw [pow_two]; abel
    rw [this, rtr_add, rtr_sub, rtr_smul, rtr_smul, ← hadef]
    have : rtr (R * Q * P + Q * R * P) = 2 := by
      have h2 : rtr (R * Q * P) = rtr (Q * (P * R)) := by
        rw [Matrix.mul_assoc, rtr_mul_comm, Matrix.mul_assoc]
      rw [rtr_add, h2, Matrix.mul_assoc, ← rtr_add, ← Matrix.mul_add, add_comm, hL, mul_smul_comm,
        rtr_smul, h1]
      norm_num
    rw [this]
  have x2 : rtr ((R - (1 / a) • 1) * R * (R - (1 / a) • 1) * (P * P)) =
      rtr (R * R * R * (P * P)) - 1 / a * (2 * rtr (P * P * (R * R))) + (1 / a) ^ 2 * a := by
    have : (R - (1 / a) • 1) * R * (R - (1 / a) • 1) * (P * P) =
        R * R * R * (P * P) - (1 / a) • ((2 : ℝ) • (R * R * (P * P))) + (1 / a) ^ 2 • (R * (P * P)) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
        smul_sub, smul_smul]
      module
    rw [this, rtr_add, rtr_sub, rtr_smul, rtr_smul, rtr_smul, e0, rtr_mul_comm (R * R)]
  have x3 : rtr (R * Q * R * P) = rtr (R * R * P * R * P) := by
    have s1 : rtr (R * (P * R) * R * P) = rtr (R * R * P * R * P) := by
      have : rtr (R * (P * R) * R * P) = rtr ((R * (P * R) * R * P)ᴴ) := (rtr_conjTranspose _).symm
      rw [this]
      simp only [conjTranspose_mul, hR.isHermitian.eq, hP.isHermitian.eq]
      rw [rtr_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hQ', mul_smul_comm, smul_mul_assoc, smul_mul_assoc, rtr_smul, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, rtr_add, s1]
    simp only [← Matrix.mul_assoc]; ring
  have x4 : 4 * rtr (Q * Q * R) = 3 * rtr (R * R * P * R * P) + rtr (R * R * R * (P * P)) := by
    have t1 : rtr (R * P * (R * P) * R) = rtr (R * R * P * R * P) := by
      rw [rtr_mul_comm]; simp only [Matrix.mul_assoc]
    have t2 : rtr (P * R * (P * R) * R) = rtr (R * R * P * R * P) := by
      rw [← rtr_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, hP.isHermitian.eq, Matrix.mul_assoc]
    have t3 : rtr (P * R * (R * P) * R) = rtr (R * R * P * R * P) := by
      rw [show P * R * (R * P) * R = P * (R * R * P * R) by simp only [Matrix.mul_assoc],
        rtr_mul_comm]
    have t4 : rtr (R * P * (P * R) * R) = rtr (R * R * R * (P * P)) := by
      rw [show R * P * (P * R) * R = R * P * P * (R * R) by simp only [Matrix.mul_assoc],
        rtr_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hQ', smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, rtr_smul, rtr_smul]
    simp only [Matrix.mul_add, Matrix.add_mul, rtr_add, t1, t2, t3, t4]
    ring
  rw [x1] at i1
  rw [x2] at i2
  rw [x3] at i1
  have ha' : a ≠ 0 := ha.ne'
  have j1 : 1 ≤ a * rtr (R * R * P * R * P) := by
    have : a * (rtr (R * R * P * R * P) - 1 / a * 2 + (1 / a) ^ 2 * a) =
      a * rtr (R * R * P * R * P) - 1 := by field_simp; ring
    nlinarith [mul_nonneg ha.le i1]
  have j2 : 2 * rtr (P * P * (R * R)) - 1 ≤ a * rtr (R * R * R * (P * P)) := by
    have : a * (rtr (R * R * R * (P * P)) - 1 / a * (2 * rtr (P * P * (R * R))) + (1 / a) ^ 2 * a) =
      a * rtr (R * R * R * (P * P)) - 2 * rtr (P * P * (R * R)) + 1 := by field_simp
    nlinarith [mul_nonneg ha.le i2]
  have : a * (4 * rtr (Q * Q * R)) = 3 * (a * rtr (R * R * P * R * P)) +
      a * rtr (R * R * R * (P * P)) := by rw [x4]; ring
  linarith

end PairErrors
