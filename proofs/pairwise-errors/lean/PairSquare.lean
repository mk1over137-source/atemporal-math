/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairRoot

/-!
# The square measurement

The operators `T^(-1) (A i)² T^(-1)` with `T = √(∑ A i ^ 2)`. Nothing is assumed about `T`; the
inverse is taken on its support.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- Let `T = √(∑ A i ^ 2)` and let `R` be Hermitian with `R T T = T`, for instance the inverse of
`T` on the support of `T`. The operators `R (A i)² R` have error at most `1 - (tr T)²`. -/
theorem measError_le_of_inverse_root {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1)
    {R : Matrix d d 𝕜} (hR : Rᴴ = R) (hRT : R * (rootSq A * rootSq A) = rootSq A) :
    measError A (fun i => R * (A i * A i) * R) ≤ 1 - rtr (rootSq A) ^ 2 := by
  have hS0 : 0 ≤ ∑ i, A i * A i := (posSemidef_sum _ fun i _ => by
    have := posSemidef_conjTranspose_mul_self (A i)
    rwa [(hA i).isHermitian.eq] at this).nonneg
  have hTT : rootSq A * rootSq A = ∑ i, A i * A i := CFC.sqrt_mul_sqrt_self _ hS0
  have h2 : 1 - measError A (fun i => R * (A i * A i) * R) =
      (∑ i, rtr (A i)) * ∑ i, rtr (A i * (R * (A i * A i) * R)) := by
    simp only [measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib, h1]; ring
  have h3 : rtr (rootSq A) = ∑ i, rtr (R * (A i * A i)) := by
    rw [← rtr_sum, ← mul_sum, ← hTT, hRT]
  have hE (i : ι) : (R * (A i * A i) * R).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (A i * R)
    rw [conjTranspose_mul, hR, (hA i).isHermitian.eq] at this
    simpa only [Matrix.mul_assoc] using this
  rw [le_sub_comm, h2, h3]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => rtr_nonneg (hA i))
    (fun i _ => rtr_mul_nonneg (hA i) (hE i)) fun i _ => ?_
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
  rw [star_eq_conjTranspose] at hC
  have h := rtr_mul_sq_le Cᴴ (A i * R * Cᴴ)
  have e1 : rtr (Cᴴᴴ * (A i * R * Cᴴ)) = rtr (R * (A i * A i)) := by
    rw [conjTranspose_conjTranspose, rtr_mul_comm, Matrix.mul_assoc, ← hC, Matrix.mul_assoc,
      rtr_mul_comm, Matrix.mul_assoc]
  have e2 : nsq Cᴴ = rtr (A i) := by rw [nsq_conjTranspose, nsq, ← hC]
  have e3 : nsq (A i * R * Cᴴ) = rtr (A i * (R * (A i * A i) * R)) := by
    rw [nsq_comm]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hR, (hA i).isHermitian.eq]
    have : A i * R * Cᴴ * (C * (R * A i)) = A i * R * (A i * (R * A i)) := by
      rw [show A i * (R * A i) = Cᴴ * C * (R * A i) by rw [← hC]]
      simp only [Matrix.mul_assoc]
    rw [this, rtr_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, e3] at h
  exact h

/-- The inverse of `T` on the support of `T`: the function `1 / x`, zero at `0`. -/
noncomputable def suppInv (T : Matrix d d 𝕜) : Matrix d d 𝕜 := cfc (fun x : ℝ => x⁻¹) T

lemma suppInv_spec {T : Matrix d d 𝕜} (hT : T.PosSemidef) :
    (suppInv T).PosSemidef ∧ suppInv T * (T * T) = T := by
  have hsa : IsSelfAdjoint T := hT.isHermitian
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ T) :=
    (Matrix.finite_real_spectrum (A := T)).continuousOn _
  refine ⟨?_, ?_⟩
  · exact (cfc_nonneg fun x hx => inv_nonneg.mpr (spectrum_nonneg_of_nonneg hT.nonneg hx) :
      0 ≤ cfc (fun x : ℝ => x⁻¹) T).posSemidef
  · change cfc (fun x : ℝ => x⁻¹) T * (T * T) = T
    nth_rw 2 3 4 [← cfc_id ℝ T hsa]
    rw [← cfc_mul id id T (hc _) (hc _), ← cfc_mul _ _ T (hc _) (hc _)]
    congr 1; funext x; simp only [id]
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · field_simp

/-- The square measurement `T^(-1) (A i)² T^(-1)`, `T = √(∑ A i ^ 2)`, with the inverse taken on the
support of `T`. -/
noncomputable def squareMeas (A : ι → Matrix d d 𝕜) (i : ι) : Matrix d d 𝕜 :=
  suppInv (rootSq A) * (A i * A i) * suppInv (rootSq A)

/-- The error of the square measurement is at most `1 - (tr T)²`. -/
theorem squareMeas_le {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) : measError A (squareMeas A) ≤ 1 - rtr (rootSq A) ^ 2 := by
  obtain ⟨hR, hRT⟩ := suppInv_spec (CFC.sqrt_nonneg (∑ i, A i * A i)).posSemidef
  exact measError_le_of_inverse_root hA h1 hR.isHermitian.eq hRT

/-- The square measurement satisfies the main bound. -/
theorem squareMeas_le_tradeoff [LinearOrder ι] (hι : 2 ≤ Fintype.card ι) {A : ι → Matrix d d 𝕜}
    (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1) :
    measError A (squareMeas A) ≤ tradeoff (Fintype.card ι - 1) (pairSum A) :=
  (squareMeas_le hA h1).trans (one_sub_sq_rtr_rootSq_le hι hA h1)

end PairErrors
