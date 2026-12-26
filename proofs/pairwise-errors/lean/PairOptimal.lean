/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairSquare
import PairSupport

/-!
# The two measurements are not better than the best one

The operators of the pretty good measurement and of the square measurement sum to the projection on
the support of the states. The missing operator does not change the error, so their errors are at
least the least error.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- Every function is continuous on the spectrum of a matrix. -/
lemma continuousOn_spectrum (S : Matrix d d 𝕜) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ S) :=
  (Matrix.finite_real_spectrum (A := S)).continuousOn _

/-- The square of the inverse square root is the inverse, both on the support. -/
lemma invSqrt_mul_self {S : Matrix d d 𝕜} (hS : S.PosSemidef) :
    invSqrt S * invSqrt S = suppInv S := by
  rw [invSqrt, suppInv, ← cfc_mul _ _ S (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)]
  refine cfc_congr fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hS.nonneg hx
  simp only [← mul_inv, Real.mul_self_sqrt hx0]

/-- `S` commutes with its inverse square root. -/
lemma invSqrt_comm {S : Matrix d d 𝕜} (hS : S.PosSemidef) : invSqrt S * S = S * invSqrt S := by
  have hsa : IsSelfAdjoint S := hS.isHermitian
  simpa only [invSqrt, cfc_id ℝ S hsa] using
    (cfc_commute_cfc (R := ℝ) (fun x => (√x)⁻¹) id S).eq

/-- `S^(-1/2) S S^(-1/2)` is the projection on the support of `S`. -/
lemma proj_support {S : Matrix d d 𝕜} (hS : S.PosSemidef) :
    let P := invSqrt S * S * invSqrt S
    IsStarProjection P ∧ (∀ v, P *ᵥ v = 0 ↔ S *ᵥ v = 0) ∧ P = S * suppInv S ∧ P = suppInv S * S := by
  have hsa : IsSelfAdjoint S := hS.isHermitian
  obtain ⟨hR, P, hP, hPP, hPS, hPR⟩ := invSqrt_spec hS
  have h1 := invSqrt_comm hS
  have e1 : invSqrt S * S * invSqrt S = S * suppInv S := by
    rw [h1, Matrix.mul_assoc, invSqrt_mul_self hS]
  have e2 : invSqrt S * S * invSqrt S = suppInv S * S := by
    rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, invSqrt_mul_self hS]
  have hPH : IsSelfAdjoint (invSqrt S * S * invSqrt S) := by
    have := (hS.mul_mul_conjTranspose_same (invSqrt S)).isHermitian
    rwa [hR.isHermitian.eq] at this
  refine ⟨⟨by rw [hP]; exact hPP, hPH⟩, fun v => ⟨fun h => ?_, fun h => ?_⟩, e1, e2⟩
  · have hSP : S * (invSqrt S * S * invSqrt S) = S := by
      have := congrArg conjTranspose hPS
      rw [← hP, conjTranspose_mul, hS.isHermitian.eq] at this
      rwa [show (invSqrt S * S * invSqrt S)ᴴ = _ from hPH] at this
    rw [← hSP, ← mulVec_mulVec, h, mulVec_zero]
  · simp only [e2]; rw [← mulVec_mulVec, h, mulVec_zero]

/-- `suppInv T` satisfies the four equations of the Moore-Penrose inverse. -/
lemma suppInv_penrose {T : Matrix d d 𝕜} (hT : T.IsHermitian) :
    T * suppInv T * T = T ∧ suppInv T * T * suppInv T = suppInv T ∧
      (T * suppInv T).IsHermitian ∧ (suppInv T * T).IsHermitian := by
  have hsa : IsSelfAdjoint T := hT
  have a : T * suppInv T = cfc (fun x : ℝ => x * x⁻¹) T := by
    rw [cfc_mul _ _ T (continuousOn_spectrum _ _) (continuousOn_spectrum _ _), cfc_id' ℝ T, suppInv]
  have b : suppInv T * T = cfc (fun x : ℝ => x⁻¹ * x) T := by
    rw [cfc_mul _ _ T (continuousOn_spectrum _ _) (continuousOn_spectrum _ _), cfc_id' ℝ T, suppInv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a]; nth_rw 2 [← cfc_id' ℝ T]
    rw [← cfc_mul _ _ T (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)]; nth_rw 2 [← cfc_id' ℝ T]
    congr 1; funext x; exact mul_inv_mul_cancel x
  · rw [b, suppInv, ← cfc_mul _ _ T (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)]
    congr 1; funext x; rcases eq_or_ne x 0 with rfl | h <;> simp_all
  · rw [a]; exact (cfc_predicate (R := ℝ) _ T : IsSelfAdjoint _)
  · rw [b]; exact (cfc_predicate (R := ℝ) _ T : IsSelfAdjoint _)

/-- Positive semidefinite operators whose sum is a projection that contains the supports of the states
have an error that is at least the least error. -/
theorem optError_le_of_support {A E : ι → Matrix d d 𝕜} [Nonempty ι] (hA : ∀ i, (A i).PosSemidef)
    (hE : ∀ i, (E i).PosSemidef) (hP : IsStarProjection (∑ i, E i))
    (hAP : ∀ i, A i * (∑ i, E i) = A i) : optError A ≤ measError A E := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let F : ι → Matrix d d 𝕜 := fun i => E i + if i = i₀ then 1 - ∑ i, E i else 0
  have hF : IsMeasurement F := by
    refine ⟨fun i => ?_, ?_⟩
    · refine (hE i).add ?_
      split_ifs
      · exact hP.one_sub.nonneg.posSemidef
      · exact PosSemidef.zero
    · simp [F, sum_add_distrib]
  refine (optError_le hA hF).trans (le_of_eq ?_)
  refine sum_congr rfl fun i _ => ?_
  have : A i * (1 - F i) = A i * (1 - E i) := by
    simp only [F]
    split_ifs
    · rw [← sub_sub, Matrix.mul_sub _ _ (1 - _), Matrix.mul_sub (A i) 1 (∑ i, E i), hAP]; simp
    · simp
  rw [this]

/-- The projection on the support of the sum fixes every term. -/
lemma mul_proj_invSqrt {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) (i : ι) :
    A i * (invSqrt (∑ i, A i) * (∑ i, A i) * invSqrt (∑ i, A i)) = A i := by
  have hS : (∑ i, A i).PosSemidef := posSemidef_sum _ fun i _ => hA i
  obtain ⟨h1, -, -, -⟩ := proj_support hS
  obtain ⟨-, Q, hQ, -, hQS, -⟩ := invSqrt_spec hS
  have h2 := congrArg conjTranspose hQS
  rw [← hQ, conjTranspose_mul, hS.isHermitian.eq, show (invSqrt (∑ i, A i) * (∑ i, A i) *
    invSqrt (∑ i, A i))ᴴ = _ from h1.isSelfAdjoint] at h2
  have := mul_eq_zero_of_sum hA (by rw [Matrix.mul_sub, Matrix.mul_one, h2, sub_self] :
    (∑ i, A i) * (1 - invSqrt (∑ i, A i) * (∑ i, A i) * invSqrt (∑ i, A i)) = 0) i
  rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at this

/-- The projection on the support of `T = √(∑ A i ^ 2)` fixes every `A i`. -/
lemma mul_proj_rootSq {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) (i : ι) :
    A i * (rootSq A * suppInv (rootSq A)) = A i := by
  have hAA : ∀ i, (A i * A i).PosSemidef := fun i => by
    have := posSemidef_conjTranspose_mul_self (A i)
    rwa [(hA i).isHermitian.eq] at this
  have hT : (rootSq A).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hTT : rootSq A * rootSq A = ∑ i, A i * A i :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_sum _ fun i _ => hAA i).nonneg
  obtain ⟨p1, -, p3, -⟩ := suppInv_penrose hT.isHermitian
  have hTP : rootSq A * (rootSq A * suppInv (rootSq A)) = rootSq A := by
    have := congrArg conjTranspose p1
    rwa [conjTranspose_mul, p3.eq, hT.isHermitian.eq] at this
  have h4 := mul_eq_zero_of_sum hAA (by rw [← hTT, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    hTP, sub_self, Matrix.mul_zero] : (∑ i, A i * A i) * (1 - rootSq A * suppInv (rootSq A)) = 0) i
  have h5 := (conjTranspose_mul_self_mul_eq_zero (A i) (1 - rootSq A * suppInv (rootSq A))).mp
    (by rw [(hA i).isHermitian.eq]; exact h4)
  rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at h5

/-- The error of the pretty good measurement is at least the least error. -/
theorem optError_le_prettyGood {A : ι → Matrix d d 𝕜} [Nonempty ι] (hA : ∀ i, (A i).PosSemidef) :
    optError A ≤ measError A (prettyGood A) := by
  have hS : (∑ i, A i).PosSemidef := posSemidef_sum _ fun i _ => hA i
  have hsum : ∑ i, prettyGood A i = invSqrt (∑ i, A i) * (∑ i, A i) * invSqrt (∑ i, A i) := by
    simp only [prettyGood, ← sum_mul, ← mul_sum]
  obtain ⟨h1, -, -, -⟩ := proj_support hS
  refine optError_le_of_support hA (fun i => ?_) (hsum ▸ h1) fun i => ?_
  · have := (hA i).mul_mul_conjTranspose_same (invSqrt (∑ j, A j))
    rwa [(invSqrt_spec hS).1.isHermitian.eq] at this
  · rw [hsum]; exact mul_proj_invSqrt hA i

/-- The error of the square measurement is at least the least error. -/
theorem optError_le_squareMeas {A : ι → Matrix d d 𝕜} [Nonempty ι] (hA : ∀ i, (A i).PosSemidef) :
    optError A ≤ measError A (squareMeas A) := by
  have hAA : ∀ i, (A i * A i).PosSemidef := fun i => by
    have := posSemidef_conjTranspose_mul_self (A i)
    rwa [(hA i).isHermitian.eq] at this
  have hS : (∑ i, A i * A i).PosSemidef := posSemidef_sum _ fun i _ => hAA i
  have hT : (rootSq A).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hTT : rootSq A * rootSq A = ∑ i, A i * A i := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  obtain ⟨hR, hRT⟩ := suppInv_spec hT
  obtain ⟨p1, -, p3, -⟩ := suppInv_penrose hT.isHermitian
  have hsum : ∑ i, squareMeas A i = rootSq A * suppInv (rootSq A) := by
    simp only [squareMeas, ← sum_mul, ← mul_sum]
    rw [← hTT, hRT]
  have hproj : IsStarProjection (rootSq A * suppInv (rootSq A)) :=
    ⟨by rw [IsIdempotentElem, ← Matrix.mul_assoc, p1], p3⟩
  refine optError_le_of_support hA (fun i => ?_) (hsum ▸ hproj) fun i => ?_
  · have := (hAA i).mul_mul_conjTranspose_same (suppInv (rootSq A))
    rwa [hR.isHermitian.eq] at this
  · rw [hsum]; exact mul_proj_rootSq hA i

end PairErrors
