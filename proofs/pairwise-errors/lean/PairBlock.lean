/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairSums
import PairBest

/-!
# Block matrices, and the certificate for five or more states: definitions

A matrix on `d × ι` is a family of blocks `block Y i j`, matrices of size `d`. `X` is positive
semidefinite with unit diagonal blocks. From a self-adjoint `J` we build `certB` and `certT`. If all
`certT C J X i` are positive semidefinite, then the least error is at most `C` times the sum of the
pair errors (`PairLinear`).
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The block `(i, j)` of a matrix on `d × ι`. -/
def block (Y : Matrix (d × ι) (d × ι) 𝕜) (i j : ι) : Matrix d d 𝕜 := fun s t => Y (s, i) (t, j)

omit [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] in
@[simp] lemma block_add (Y Z : Matrix (d × ι) (d × ι) 𝕜) (i j : ι) :
    block (Y + Z) i j = block Y i j + block Z i j := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] in
@[simp] lemma block_sub (Y Z : Matrix (d × ι) (d × ι) 𝕜) (i j : ι) :
    block (Y - Z) i j = block Y i j - block Z i j := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] in
lemma block_conjTranspose (Y : Matrix (d × ι) (d × ι) 𝕜) (i j : ι) :
    block Yᴴ i j = (block Y j i)ᴴ := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] in
/-- For a self-adjoint matrix the block `(j, i)` is the adjoint of the block `(i, j)`. -/
lemma block_symm {Y : Matrix (d × ι) (d × ι) 𝕜} (hY : Y.IsHermitian) (i j : ι) :
    (block Y i j)ᴴ = block Y j i := by rw [← block_conjTranspose, hY.eq]

omit [DecidableEq ι] [DecidableEq d] in
lemma block_mul (Y Z : Matrix (d × ι) (d × ι) 𝕜) (i j : ι) :
    block (Y * Z) i j = ∑ l, block Y i l * block Z l j := by
  ext s t
  simp only [block, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]

omit [Fintype ι] [Fintype d] [DecidableEq d] in
lemma block_blockDiagonal (D : ι → Matrix d d 𝕜) (i j : ι) :
    block (blockDiagonal D) i j = if i = j then D i else 0 := by
  ext s t
  simp only [block, blockDiagonal_apply]
  split_ifs <;> rfl

omit [DecidableEq d] in
lemma block_mul_blockDiagonal (Y : Matrix (d × ι) (d × ι) 𝕜) (D : ι → Matrix d d 𝕜) (i j : ι) :
    block (Y * blockDiagonal D) i j = block Y i j * D j := by
  simp [block_mul, block_blockDiagonal]

omit [DecidableEq d] in
lemma block_mul_blockDiagonal_mul (Y Z : Matrix (d × ι) (d × ι) 𝕜) (D : ι → Matrix d d 𝕜)
    (i j : ι) : block (Y * blockDiagonal D * Z) i j = ∑ l, block Y i l * D l * block Z l j := by
  simp only [block_mul (Y * blockDiagonal D), block_mul_blockDiagonal]

/-! ### The certificate -/

/-- `(√(1 + 4 Q) - 1) / 2`, the positive solution `R` of `R + R² = Q`. -/
noncomputable def halfRoot (Q : Matrix d d 𝕜) : Matrix d d 𝕜 :=
  (1 / 2 : ℝ) • (CFC.sqrt (1 + (4 : ℝ) • Q) - 1)

/-- The block diagonal part of `J` that is not used in the estimate of the pairs. -/
noncomputable def certB (C : ℝ) (J : Matrix (d × ι) (d × ι) 𝕜) (i : ι) : Matrix d d 𝕜 :=
  block J i i - 1 - C • ∑ j ∈ univ.erase i, halfRoot ((C⁻¹ ^ 2) • (block J i j * block J j i))

/-- The operator that multiplies the weight `D i`. -/
noncomputable def certT (C : ℝ) (J X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) : Matrix d d 𝕜 :=
  1 - block (X * (J - (blockDiagonal (certB C J) : Matrix (d × ι) (d × ι) 𝕜)) * X) i i

/-- `1 - (X J X)_ii`. -/
noncomputable def certS (J X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) : Matrix d d 𝕜 :=
  1 - block (X * J * X) i i

/-- The left side of the inequality (G). `z i` is a free operator and `n` is the number of states
minus one. -/
noncomputable def certG (C n : ℝ) (J : Matrix (d × ι) (d × ι) 𝕜) (z : ι → Matrix d d 𝕜) (i : ι) :
    Matrix d d 𝕜 :=
  C • (block J i i - 1)
    + n⁻¹ • (z i * (block J i i - 1) + (block J i i - 1) * z i - z i * z i)
    - ∑ j ∈ univ.erase i, block J i j * block J j i

/-- The factor `1 + z i / (n C)`. -/
noncomputable def certH (C n : ℝ) (z : ι → Matrix d d 𝕜) (i : ι) : Matrix d d 𝕜 :=
  1 + (n * C)⁻¹ • z i

end PairErrors
