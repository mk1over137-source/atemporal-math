/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairFrame

/-!
# The pair error and the trace norm

The pair error is defined as an infimum over tests. Here is the usual formula with the trace norm.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- Trace norm, `tr √(Dᴴ D)`. -/
noncomputable def traceNorm (D : Matrix d d 𝕜) : ℝ := rtr (CFC.sqrt (Dᴴ * D))

/-- The trace norm of a Hermitian matrix is the trace of its positive and negative parts. -/
lemma traceNorm_eq (D : Matrix d d 𝕜) (hD : Dᴴ = D) : traceNorm D = rtr D⁺ + rtr D⁻ := by
  have h : IsSelfAdjoint D := hD
  have := CFC.posPart_add_negPart D h
  rw [← rtr_add, this]; rfl

/-- The projection on the positive part, as a test. -/
lemma exists_posPart_test (D : Matrix d d 𝕜) (hD : Dᴴ = D) :
    ∃ P : Matrix d d 𝕜, IsTest P ∧ D * P = D⁺ := by
  have hsa : IsSelfAdjoint D := hD
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ D) :=
    (Matrix.finite_real_spectrum (A := D)).continuousOn _
  let f : ℝ → ℝ := fun x => if 0 < x then 1 else 0
  refine ⟨cfc f D, isTest_of_proj ?_ ?_, ?_⟩
  · exact (cfc_predicate f D : IsSelfAdjoint _)
  · rw [← cfc_mul f f D (hc _) (hc _)]
    congr 1; funext x; simp only [f]; split_ifs <;> simp
  · nth_rw 1 [← cfc_id ℝ D hsa]
    rw [← cfc_mul id f D (hc _) (hc _), CFC.posPart_def,
      cfcₙ_eq_cfc (hf := by fun_prop) (hf0 := by simp)]
    congr 1; funext x; simp only [f, id]; split_ifs with h
    · simp [posPart_eq_self.mpr h.le]
    · simp [posPart_eq_zero.mpr (not_lt.mp h)]

/-- **The formula of Helstrom.** The pair error is `(tr A + tr B - |A - B|₁) / 2`, for all positive
semidefinite `A` and `B`, and it is attained. -/
theorem pairError_eq {A B : Matrix d d 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    pairError A B = (rtr A + rtr B - traceNorm (A - B)) / 2 ∧
      ∃ M, IsTest M ∧ testError A B M = pairError A B := by
  have hD : (A - B)ᴴ = A - B := by
    rw [conjTranspose_sub, hA.isHermitian.eq, hB.isHermitian.eq]
  have hsa : IsSelfAdjoint (A - B) := hD
  obtain ⟨P, hP, hDP⟩ := exists_posPart_test (A - B) hD
  have e (M : Matrix d d 𝕜) : testError A B M = rtr A - rtr ((A - B) * M) := by
    simp only [testError, sub_sub_cancel, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, rtr_sub]
    ring
  have hpn : (A - B)⁺ - (A - B)⁻ = A - B := CFC.posPart_sub_negPart _ hsa
  have hp : ((A - B)⁺).PosSemidef := (CFC.posPart_nonneg _).posSemidef
  have hn : ((A - B)⁻).PosSemidef := (CFC.negPart_nonneg _).posSemidef
  have h1 : rtr A - rtr (A - B)⁺ = pairError A B := by
    refine le_antisymm (le_pairError fun M hM => ?_) ?_
    · rw [e]
      have a1 := rtr_mul_nonneg hp hM.2
      have a2 := rtr_mul_nonneg hn hM.1
      have a3 : rtr ((A - B) * M) = rtr ((A - B)⁺ * M) - rtr ((A - B)⁻ * M) := by
        rw [← rtr_sub, ← Matrix.sub_mul, hpn]
      rw [Matrix.mul_sub, Matrix.mul_one, rtr_sub] at a1
      linarith
    · have := pairError_le hA hB hP
      rwa [e, hDP] at this
  refine ⟨?_, P, hP, by rw [e, hDP, h1]⟩
  have h2 : rtr (A - B)⁺ - rtr (A - B)⁻ = rtr A - rtr B := by rw [← rtr_sub, hpn, rtr_sub]
  rw [traceNorm_eq _ hD, ← h1]
  linarith

/-- The pair error is symmetric. -/
theorem pairError_comm (A B : Matrix d d 𝕜) : pairError A B = pairError B A := by
  have h (A B : Matrix d d 𝕜) : {r | ∃ M : Matrix d d 𝕜, IsTest M ∧ r = testError A B M} ⊆
      {r | ∃ M : Matrix d d 𝕜, IsTest M ∧ r = testError B A M} := by
    rintro _ ⟨M, hM, rfl⟩
    exact ⟨1 - M, ⟨hM.2, by simpa using hM.1⟩, by simp [testError, add_comm]⟩
  exact congrArg sInf ((h A B).antisymm (h B A))

end PairErrors
