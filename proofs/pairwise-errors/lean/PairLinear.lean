/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairHalf
import PairStates

/-!
# The bound for the sum of the pair errors that is linear in the weights

Let `G = X D X` be the block form of the states (`PairStates`). For every self-adjoint block matrix `J`
the bound of `PairHalf` with `z = - J_ij / C`, summed over the pairs, gives
`optError A + ∑ tr (D i * certT C J X i) ≤ C * pairSum A`. So the theorem follows if all
`certT C J X i` are positive semidefinite.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The term of the pair `(i, j)` that depends on `halfRoot`. -/
noncomputable def halfTerm (C : ℝ) (J : Matrix (d × ι) (d × ι) 𝕜) (i j : ι) : Matrix d d 𝕜 :=
  halfRoot ((C⁻¹ ^ 2) • (block J i j * block J j i))

omit [Fintype ι] [LinearOrder ι] in
/-- The bound for the pair `(i, j)` with `z = - J_ij / C`. -/
lemma pair_linear {C : ℝ} (hC : 0 < C) {J : Matrix (d × ι) (d × ι) 𝕜} (hJ : J.IsHermitian)
    (a : ι → Matrix d d 𝕜) (i j : ι) :
    0 ≤ C * pairError (a i * (a i)ᴴ) (a j * (a j)ᴴ)
      + (rtr (block J i j * ((a j)ᴴ * a i)) + C * rtr ((a i)ᴴ * a i * halfTerm C J i j))
      + (rtr (block J j i * ((a i)ᴴ * a j)) + C * rtr ((a j)ᴴ * a j * halfTerm C J j i)) := by
  have h := two_rtr_le_pairError (a i) (a j) (-(C⁻¹ • block J i j))
  have e1 : -(C⁻¹ • block J i j) * (-(C⁻¹ • block J i j))ᴴ
      = (C⁻¹ ^ 2) • (block J i j * block J j i) := by
    rw [conjTranspose_neg, conjTranspose_smul, star_trivial, block_symm hJ, neg_mul_neg,
      smul_mul_smul_comm, sq]
  have e2 : (-(C⁻¹ • block J i j))ᴴ * -(C⁻¹ • block J i j)
      = (C⁻¹ ^ 2) • (block J j i * block J i j) := by
    rw [conjTranspose_neg, conjTranspose_smul, star_trivial, block_symm hJ, neg_mul_neg,
      smul_mul_smul_comm, sq]
  have e3 : rtr (block J j i * ((a i)ᴴ * a j)) = rtr (block J i j * ((a j)ᴴ * a i)) := by
    rw [← rtr_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      block_symm hJ, rtr_mul_comm]
  rw [e1, e2, Matrix.neg_mul, smul_mul_assoc, rtr_neg, rtr_smul] at h
  rw [e3, halfTerm, halfTerm]
  have h1 := mul_le_mul_of_nonneg_left h hC.le
  have h2 : C * (2 * -(C⁻¹ * rtr (block J i j * ((a j)ᴴ * a i))))
      = -(2 * rtr (block J i j * ((a j)ᴴ * a i))) := by field_simp
  rw [h2] at h1
  linarith

/-- The sum over all pairs. The last term has the sum of the half roots from `certB`. -/
lemma sum_linear {C : ℝ} (hC : 0 < C) {J : Matrix (d × ι) (d × ι) 𝕜} (hJ : J.IsHermitian)
    (a : ι → Matrix d d 𝕜) :
    0 ≤ C * pairSum (fun i => a i * (a i)ᴴ)
      + ((∑ i, ∑ j, rtr (block J i j * ((a j)ᴴ * a i))) - ∑ i, rtr (block J i i * ((a i)ᴴ * a i)))
      + C * ∑ i, rtr ((a i)ᴴ * a i * ∑ j ∈ univ.erase i, halfTerm C J i j) := by
  have h := sum_nonneg fun p (_ : p ∈ pairs ι) => pair_linear hC hJ a p.1 p.2
  have s := sum_pairs_symm fun i j =>
    rtr (block J i j * ((a j)ᴴ * a i)) + C * rtr ((a i)ᴴ * a i * halfTerm C J i j)
  simp only [add_assoc, sum_add_distrib, ← mul_sum] at h s
  have e : ∑ i, rtr ((a i)ᴴ * a i * ∑ j ∈ univ.erase i, halfTerm C J i j)
      = ∑ i, ∑ j, rtr ((a i)ᴴ * a i * halfTerm C J i j)
        - ∑ i, rtr ((a i)ᴴ * a i * halfTerm C J i i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, rtr_sum, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]
  rw [e, pairSum]
  linarith

omit [DecidableEq d] in
/-- `tr (Y X D X)` in terms of the weights `D i`. -/
lemma rtr_mul_form (X Y : Matrix (d × ι) (d × ι) 𝕜) (D : ι → Matrix d d 𝕜) :
    rtr (Y * (X * blockDiagonal D * X)) = ∑ i, rtr (D i * block (X * Y * X) i i) := by
  have h : rtr (Y * (X * blockDiagonal D * X)) = rtr (X * Y * X * blockDiagonal D) := by
    rw [← Matrix.mul_assoc, rtr_mul_comm]; simp only [← Matrix.mul_assoc]
  rw [h, rtr_eq_sum_block]
  exact sum_congr rfl fun i _ => by rw [block_mul_blockDiagonal, rtr_mul_comm]

/-- **Reduction to the certificate.** If for every positive semidefinite `X` with unit diagonal blocks
there is a self-adjoint `J` for which all `certT C J X i` are positive semidefinite, then the least
error is at most `C` times the sum of the pair errors. -/
theorem optError_le_of_cert [Nonempty ι] {C : ℝ} (hC : 0 < C) {A : ι → Matrix d d 𝕜}
    (hA : ∀ i, (A i).PosSemidef)
    (h : ∀ X : Matrix (d × ι) (d × ι) 𝕜, X.PosSemidef → (∀ i, block X i i = 1) →
      ∃ J : Matrix (d × ι) (d × ι) 𝕜, J.IsHermitian ∧ ∀ i, (certT C J X i).PosSemidef) :
    optError A ≤ C * pairSum A := by
  obtain ⟨a, D, X, haA, hD, hX, hX1, hG, hopt⟩ := exists_blockForm hA
  obtain ⟨J, hJ, hT⟩ := h X hX hX1
  have h1 := sum_linear hC hJ a
  have hA' : (fun i => a i * (a i)ᴴ) = A := funext haA
  rw [hA'] at h1
  set G := X * blockDiagonal D * X with hGdef
  simp only [hG] at h1
  -- the trace of `J G`
  have h2 : ∑ i, ∑ j, rtr (block J i j * block G j i) = rtr (J * G) := by
    rw [rtr_eq_sum_block]
    exact sum_congr rfl fun i _ => by rw [block_mul, rtr_sum]
  -- the trace of `B G`
  have h3 : rtr (blockDiagonal (certB C J) * G) = ∑ i, rtr (block J i i * block G i i)
      - ∑ i, rtr (block G i i)
      - C * ∑ i, rtr (block G i i * ∑ j ∈ univ.erase i, halfTerm C J i j) := by
    rw [rtr_mul_comm, rtr_eq_sum_block, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [block_mul_blockDiagonal, certB, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, rtr_sub,
      rtr_sub, mul_smul_comm, rtr_smul, rtr_mul_comm _ (block J i i)]
    rfl
  have h4 := rtr_mul_form X (J - blockDiagonal (certB C J)) D
  rw [← hGdef, Matrix.sub_mul, rtr_sub] at h4
  have h5 : 0 ≤ ∑ i, rtr (D i * certT C J X i) :=
    sum_nonneg fun i _ => rtr_mul_nonneg (hD i) (hT i)
  simp only [certT, Matrix.mul_sub (D _), Matrix.mul_one, rtr_sub, sum_sub_distrib] at h5
  rw [h2] at h1
  rw [hopt]
  linarith

end PairErrors
