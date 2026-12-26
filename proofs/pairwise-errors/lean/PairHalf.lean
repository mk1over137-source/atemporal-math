/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairBlock

/-!
# The function `halfRoot` and a lower bound for the error of a pair

`halfRoot Q` is the only positive semidefinite solution `R` of `R + R² = Q`. For every matrix `z` the
error of the pair `a aᴴ`, `b bᴴ` is bounded from below by an expression that is linear in the products
`aᴴ a`, `bᴴ b` and `bᴴ a`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The positive semidefinite solution of `R + R² = Q` is unique. -/
lemma halfRoot_eq {Q R : Matrix d d 𝕜} (hR : R.PosSemidef) (h : R + R * R = Q) : halfRoot Q = R := by
  have h0 : (1 + (2 : ℝ) • R).PosSemidef := PosSemidef.one.add (hR.smul (by norm_num))
  have h1 : (1 + (2 : ℝ) • R) * (1 + (2 : ℝ) • R) = 1 + (4 : ℝ) • Q := by
    rw [← h]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm]
    module
  rw [halfRoot, CFC.sqrt_unique h1 h0.nonneg, add_sub_cancel_left, smul_smul]
  norm_num

/-- There is a positive semidefinite solution of `R + R² = Q`. -/
lemma exists_half {Q : Matrix d d 𝕜} (hQ : Q.PosSemidef) :
    ∃ R : Matrix d d 𝕜, R.PosSemidef ∧ R + R * R = Q := by
  have hsa : IsSelfAdjoint Q := hQ.isHermitian
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ Q) :=
    (Matrix.finite_real_spectrum (A := Q)).continuousOn _
  have hpos : ∀ x ∈ spectrum ℝ Q, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hQ.nonneg hx
  let f : ℝ → ℝ := fun x => (√(1 + 4 * x) - 1) / 2
  refine ⟨cfc f Q, (cfc_nonneg fun x hx => ?_ : 0 ≤ cfc f Q).posSemidef, ?_⟩
  · have := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 1 + 4 * x by linarith [hpos x hx])
    simp only [f]; linarith
  · rw [← cfc_mul f f Q (hc _) (hc _), ← cfc_add Q f _ (hc _) (hc _)]
    nth_rw 2 [← cfc_id ℝ Q hsa]
    refine cfc_congr fun x hx => ?_
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * x by linarith [hpos x hx])
    simp only [f, id]; linarith

lemma halfRoot_posSemidef {Q : Matrix d d 𝕜} (hQ : Q.PosSemidef) : (halfRoot Q).PosSemidef := by
  obtain ⟨R, hR, h⟩ := exists_half hQ
  rwa [halfRoot_eq hR h]

lemma halfRoot_add_mul_self {Q : Matrix d d 𝕜} (hQ : Q.PosSemidef) :
    halfRoot Q + halfRoot Q * halfRoot Q = Q := by
  obtain ⟨R, hR, h⟩ := exists_half hQ
  rwa [halfRoot_eq hR h]

/-- `halfRoot (zᴴ z) = zᴴ (1 + halfRoot (z zᴴ))⁻¹ z`. -/
lemma halfRoot_conjTranspose_mul (z : Matrix d d 𝕜) :
    ∃ W : Matrix d d 𝕜, W.PosSemidef ∧ (1 + halfRoot (z * zᴴ)) * W = 1 ∧
      W * (1 + halfRoot (z * zᴴ)) = 1 ∧ halfRoot (zᴴ * z) = zᴴ * W * z := by
  have hQ := posSemidef_self_mul_conjTranspose z
  have hH := halfRoot_posSemidef hQ
  have hE := halfRoot_add_mul_self hQ
  set H := halfRoot (z * zᴴ)
  have hp : (1 + H).PosDef := PosDef.one.add_posSemidef hH
  have hu : IsUnit (1 + H).det := (isUnit_iff_isUnit_det _).mp hp.isUnit
  have h1 : (1 + H) * (1 + H)⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (1 + H)⁻¹ * (1 + H) = 1 := nonsing_inv_mul _ hu
  have hW : (1 + H)⁻¹.PosSemidef := hp.inv.posSemidef
  set W := (1 + H)⁻¹
  refine ⟨W, hW, h1, h2, halfRoot_eq (hW.conjTranspose_mul_mul_same z) ?_⟩
  have e1 : W * (z * zᴴ) * W = W * H := by
    calc W * (z * zᴴ) * W = W * H * ((1 + H) * W) := by
          rw [← hE]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
      _ = W * H := by rw [h1, Matrix.mul_one]
  have e2 : W + W * H = 1 := by rw [← h2, Matrix.mul_add, Matrix.mul_one]
  calc zᴴ * W * z + zᴴ * W * z * (zᴴ * W * z) = zᴴ * (W + W * (z * zᴴ) * W) * z := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    _ = zᴴ * z := by rw [e1, e2, Matrix.mul_one]

/-- A completed square, one half of the bound for a pair. -/
lemma half_posSemidef (a b z : Matrix d d 𝕜) :
    (a * (1 + halfRoot (z * zᴴ)) * aᴴ + b * halfRoot (zᴴ * z) * bᴴ
      - a * z * bᴴ - b * zᴴ * aᴴ).PosSemidef := by
  obtain ⟨W, hW, h1, h2, h3⟩ := halfRoot_conjTranspose_mul z
  have hH := (halfRoot_posSemidef (posSemidef_self_mul_conjTranspose z)).isHermitian.eq
  rw [h3]
  set K := 1 + halfRoot (z * zᴴ) with hK
  have hKH : Kᴴ = K := by rw [hK, conjTranspose_add, conjTranspose_one, hH]
  have h := hW.mul_mul_conjTranspose_same (a * K - b * zᴴ)
  have e : (a * K - b * zᴴ) * W * (a * K - b * zᴴ)ᴴ
      = a * K * aᴴ + b * (zᴴ * W * z) * bᴴ - a * z * bᴴ - b * zᴴ * aᴴ := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hKH]
    calc _ = a * (K * W) * K * aᴴ - a * (K * W) * z * bᴴ - b * zᴴ * (W * K) * aᴴ
          + b * (zᴴ * W * z) * bᴴ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = _ := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one]; abel
  rwa [e] at h

/-- **The bound for one pair.** It is linear in `aᴴ a`, `bᴴ b` and `bᴴ a`. -/
theorem two_rtr_le_pairError (a b z : Matrix d d 𝕜) :
    2 * rtr (z * (bᴴ * a)) ≤ pairError (a * aᴴ) (b * bᴴ)
      + rtr (aᴴ * a * halfRoot (z * zᴴ)) + rtr (bᴴ * b * halfRoot (zᴴ * z)) := by
  have h : 2 * rtr (z * (bᴴ * a)) - rtr (aᴴ * a * halfRoot (z * zᴴ))
      - rtr (bᴴ * b * halfRoot (zᴴ * z)) ≤ pairError (a * aᴴ) (b * bᴴ) := by
    refine le_pairError fun M hM => ?_
    have h1 := rtr_mul_nonneg hM.2 (half_posSemidef a b z)
    have h2 := rtr_mul_nonneg hM.1 (half_posSemidef b a zᴴ)
    rw [conjTranspose_conjTranspose] at h2
    set H := halfRoot (z * zᴴ)
    set H' := halfRoot (zᴴ * z)
    have e1 : rtr (z * (bᴴ * a)) = rtr (a * z * bᴴ) := by
      rw [← Matrix.mul_assoc, rtr_mul_comm, Matrix.mul_assoc]
    have e2 : rtr (b * zᴴ * aᴴ) = rtr (a * z * bᴴ) := by
      rw [← rtr_conjTranspose]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have e3 : rtr (aᴴ * a * H) = rtr (a * H * aᴴ) := by
      rw [Matrix.mul_assoc, rtr_mul_comm]
    have e4 : rtr (bᴴ * b * H') = rtr (b * H' * bᴴ) := by
      rw [Matrix.mul_assoc, rtr_mul_comm]
    have e5 : rtr (a * aᴴ * (1 - M)) = rtr (a * aᴴ) - rtr (M * (a * aᴴ)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, rtr_sub, rtr_mul_comm _ M]
    have e6 : rtr (b * bᴴ * M) = rtr (M * (b * bᴴ)) := rtr_mul_comm _ _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_one, rtr_add, rtr_sub] at h1 h2
    rw [testError, sub_sub_cancel, e1, e3, e4, e5, e6]
    linarith
  linarith

end PairErrors
