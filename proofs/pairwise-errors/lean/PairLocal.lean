/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairHalf
import PairLyapunov

/-!
# The local step of the certificate for five or more states

The inequalities (G) and (T) for `certG` and `certS` imply that every `certT` is positive semidefinite.
The proof uses only squares and the equation `L Y + Y L = Q`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

section square

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

omit [DecidableEq d] in
/-- The square of a Hermitian matrix is positive semidefinite. -/
private lemma posSemidef_mul_self {Y : Matrix d d 𝕜} (hY : Y.IsHermitian) : (Y * Y).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self Y
  rwa [hY.eq] at this

/-- If `L` is positive definite and `L Y + Y L` is positive semidefinite, then so is `Y`. -/
private lemma posSemidef_of_lyapunov {L Y : Matrix d d 𝕜} (hL : L.PosDef) (hY : Y.IsHermitian)
    (h : (Y * L + L * Y).PosSemidef) : Y.PosSemidef := by
  obtain ⟨R, hR, hRL⟩ := exists_lyapunov hL (h.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at hRL
  have hDH : (Y - R)ᴴ = Y - R := (hY.sub hR.isHermitian).eq
  have h0 : (Y - R) * L + L * (Y - R) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_comm, hRL, sub_self]
  have h1 : rtr ((Y - R) * ((Y - R) * L + L * (Y - R))) = 0 := by rw [h0]; simp
  have h2 : rtr ((Y - R) * ((Y - R) * L)) = rtr ((Y - R)ᴴ * L * (Y - R)) := by
    rw [rtr_mul_comm, hDH]
  rw [Matrix.mul_add, rtr_add, h2, hDH, ← Matrix.mul_assoc (Y - R) L] at h1
  have h3 : Y - R = 0 := eq_zero_of_rtr hL (by rw [hDH]; linarith)
  rw [sub_eq_zero.mp h3]
  exact hR

omit [DecidableEq d] in
/-- `n ∑ R_j² - (∑ R_j)²` for `n` matrices, written as a sum of squares. -/
private lemma sum_mul_self_eq {κ : Type*} (s : Finset κ) {n : ℝ} (hn : 0 < n) (hs : (#s : ℝ) = n)
    (R : κ → Matrix d d 𝕜) :
    (n ^ 2)⁻¹ • ∑ j ∈ s, (∑ k ∈ s, R k - n • R j) * (∑ k ∈ s, R k - n • R j) =
      ∑ j ∈ s, R j * R j - n⁻¹ • ((∑ k ∈ s, R k) * ∑ k ∈ s, R k) := by
  set S := ∑ k ∈ s, R k with hS
  have e (j : κ) : (S - n • R j) * (S - n • R j) =
      S * S - n • (S * R j) - n • (R j * S) + n ^ 2 • (R j * R j) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  simp only [e, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← mul_sum, ← sum_mul, sum_const, ← hS]
  rw [← Nat.cast_smul_eq_nsmul ℝ, hs, mul_smul_comm]
  have : n ≠ 0 := hn.ne'
  match_scalars <;> field_simp
  ring

/-- The algebraic identity behind the local step. `M = J_ii - 1`, `S = ∑ R_j`, `Q = ∑ R_j²`. -/
private lemma local_identity {C n : ℝ} (hC : C ≠ 0) (hn : n ≠ 0) (M S Q z : Matrix d d 𝕜) :
    C • ((M - C • S) * ((1 / 2 : ℝ) • 1 + (n * C)⁻¹ • z)
        + ((1 / 2 : ℝ) • 1 + (n * C)⁻¹ • z) * (M - C • S)) =
      (C • M + n⁻¹ • (z * M + M * z - z * z) - C ^ 2 • (S + Q))
        + n⁻¹ • ((z - C • S) * (z - C • S)) + C ^ 2 • (Q - n⁻¹ • (S * S)) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc,
    mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  match_scalars <;> field_simp <;> ring

/-- The local step for one index: the block `B = M - C S` is positive semidefinite, and so is `A + B`. -/
private lemma local_step {C n : ℝ} (hC : 0 < C) (hn : 0 < n) {M S Q z A : Matrix d d 𝕜}
    (hM : M.IsHermitian) (hS : S.IsHermitian) (hz : z.PosSemidef)
    (hQ : (Q - n⁻¹ • (S * S)).PosSemidef)
    (hG : (C • M + n⁻¹ • (z * M + M * z - z * z) - C ^ 2 • (S + Q)).PosSemidef)
    (hT : (C • ((1 + (n * C)⁻¹ • z) * A * (1 + (n * C)⁻¹ • z))
      + (C • M + n⁻¹ • (z * M + M * z - z * z) - C ^ 2 • (S + Q))).PosSemidef) :
    (M - C • S).PosSemidef ∧ (A + (M - C • S)).PosSemidef := by
  have hid := local_identity hC.ne' hn.ne' M S Q z
  set G := C • M + n⁻¹ • (z * M + M * z - z * z) - C ^ 2 • (S + Q) with hGdef
  set K := n⁻¹ • ((z - C • S) * (z - C • S)) + C ^ 2 • (Q - n⁻¹ • (S * S)) with hKdef
  have hCS : (C • S).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, hS.eq, star_trivial]
  have hK : K.PosSemidef :=
    ((posSemidef_mul_self (hz.isHermitian.sub hCS)).smul (by positivity)).add (hQ.smul (by positivity))
  have hg : ((n * C)⁻¹ • z).PosSemidef := hz.smul (by positivity)
  set g := (n * C)⁻¹ • z with hgdef
  rw [add_assoc, ← hKdef] at hid
  have hB : (M - C • S).PosSemidef := by
    refine posSemidef_of_lyapunov ((PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)).add_posSemidef hg)
      (hM.sub hCS) ?_
    have := (hG.add hK).smul (inv_nonneg.mpr hC.le)
    rwa [← hid, smul_smul, inv_mul_cancel₀ hC.ne', one_smul] at this
  refine ⟨hB, ?_⟩
  set B := M - C • S with hBdef
  have hh : (1 + g).PosDef := PosDef.one.add_posSemidef hg
  have hgBg : (g * B * g).PosSemidef := by
    have := hB.conjTranspose_mul_mul_same g
    rwa [hg.isHermitian.eq] at this
  have e : C • ((1 + g) * (A + B) * (1 + g)) = (C • ((1 + g) * A * (1 + g)) + G) + K + C • (g * B * g) := by
    rw [add_assoc _ G K, ← hid]
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
      Matrix.mul_one]
    module
  have h1 : ((1 + g) * (A + B) * (1 + g)).PosSemidef := by
    have := ((hT.add hK).add (hgBg.smul hC.le)).smul (inv_nonneg.mpr hC.le)
    rwa [← e, smul_smul, inv_mul_cancel₀ hC.ne', one_smul] at this
  have h2 := h1.conjTranspose_mul_mul_same (1 + g)⁻¹
  have hu : IsUnit (1 + g).det := (isUnit_iff_isUnit_det _).mp hh.isUnit
  rw [hh.inv.isHermitian.eq] at h2
  have e2 : (1 + g)⁻¹ * ((1 + g) * (A + B) * (1 + g)) * (1 + g)⁻¹ = A + B := by
    rw [Matrix.mul_assoc (1 + g), ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
  rwa [e2] at h2

end square

section block

variable {ι d 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- `T_i = S_i + ∑ X_ij B_j X_ji`. -/
private lemma certT_eq (C : ℝ) (J X : Matrix (d × ι) (d × ι) 𝕜) (i : ι) :
    certT C J X i = certS J X i + ∑ j, block X i j * certB C J j * block X j i := by
  rw [certT, certS, ← block_mul_blockDiagonal_mul, Matrix.mul_sub, Matrix.sub_mul]
  ext a b
  simp only [block, Matrix.sub_apply, Matrix.add_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The operators `R_j`, the terms of the sum in `certB`. -/
private lemma halfRoot_block {C : ℝ} (hC : C ≠ 0) {J : Matrix (d × ι) (d × ι) 𝕜} (hJ : J.IsHermitian)
    (i j : ι) :
    (halfRoot ((C⁻¹ ^ 2) • (block J i j * block J j i))).IsHermitian ∧
      block J i j * block J j i = C ^ 2 • (halfRoot ((C⁻¹ ^ 2) • (block J i j * block J j i))
        + halfRoot ((C⁻¹ ^ 2) • (block J i j * block J j i))
          * halfRoot ((C⁻¹ ^ 2) • (block J i j * block J j i))) := by
  have h : ((C⁻¹ ^ 2) • (block J i j * block J j i)).PosSemidef := by
    rw [← block_symm hJ i j]
    exact (posSemidef_self_mul_conjTranspose _).smul (by positivity)
  refine ⟨(halfRoot_posSemidef h).isHermitian, ?_⟩
  rw [halfRoot_add_mul_self h, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hC), one_smul]

/-- The blocks `B_i`, and the sums `S_i + B_i`, are positive semidefinite. -/
lemma certB_posSemidef {C n : ℝ} (hC : 0 < C) (hn : 0 < n) (hcard : (Fintype.card ι : ℝ) = n + 1)
    {J X : Matrix (d × ι) (d × ι) 𝕜} (hJ : J.IsHermitian) {z : ι → Matrix d d 𝕜} (i : ι)
    (hz : (z i).PosSemidef) (hG : (certG C n J z i).PosSemidef)
    (hT : (C • (certH C n z i * certS J X i * certH C n z i) + certG C n J z i).PosSemidef) :
    (certB C J i).PosSemidef ∧ (certS J X i + certB C J i).PosSemidef := by
  set R : ι → Matrix d d 𝕜 := fun j => halfRoot ((C⁻¹ ^ 2) • (block J i j * block J j i)) with hR
  have hRH (j : ι) : (R j).IsHermitian := (halfRoot_block hC.ne' hJ i j).1
  have hSH : (∑ j ∈ univ.erase i, R j).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun j _ => (hRH j).eq
  have hV : ∑ j ∈ univ.erase i, block J i j * block J j i =
      C ^ 2 • (∑ j ∈ univ.erase i, R j + ∑ j ∈ univ.erase i, R j * R j) := by
    rw [← sum_add_distrib, smul_sum]
    exact sum_congr rfl fun j _ => (halfRoot_block hC.ne' hJ i j).2
  have hs : (#(univ.erase i) : ℝ) = n := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), hcard]
    simp
  have hQ : (∑ j ∈ univ.erase i, R j * R j
      - n⁻¹ • ((∑ j ∈ univ.erase i, R j) * ∑ j ∈ univ.erase i, R j)).PosSemidef := by
    rw [← sum_mul_self_eq _ hn hs]
    refine (posSemidef_sum _ fun j _ => posSemidef_mul_self (hSH.sub ?_)).smul (by positivity)
    rw [Matrix.IsHermitian, conjTranspose_smul, (hRH j).eq, star_trivial]
  have hM : (block J i i - 1).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, block_symm hJ, conjTranspose_one]
  rw [certG, hV] at hG hT
  exact local_step hC hn hM hSH hz hQ hG hT

end block

/-- **The local step.** The inequalities (G) and (T) give that every `certT` is positive
semidefinite. -/
theorem certT_posSemidef {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d]
    [RCLike 𝕜] {C n : ℝ} (hC : 0 < C) (hn : 0 < n) (hcard : (Fintype.card ι : ℝ) = n + 1)
    {J X : Matrix (d × ι) (d × ι) 𝕜} (hJ : J.IsHermitian) (hX : X.PosSemidef)
    (hX1 : ∀ i, block X i i = 1) {z : ι → Matrix d d 𝕜} (hz : ∀ i, (z i).PosSemidef)
    (hG : ∀ i, (certG C n J z i).PosSemidef)
    (hT : ∀ i, (C • (certH C n z i * certS J X i * certH C n z i) + certG C n J z i).PosSemidef)
    (i : ι) : (certT C J X i).PosSemidef := by
  have h (j : ι) := certB_posSemidef (X := X) hC hn hcard hJ j (hz j) (hG j) (hT j)
  rw [certT_eq, ← add_sum_erase _ _ (mem_univ i), hX1, Matrix.one_mul, Matrix.mul_one, ← add_assoc]
  refine (h i).2.add (posSemidef_sum _ fun j _ => ?_)
  rw [← block_symm hX.isHermitian i j]
  exact (h j).1.mul_mul_conjTranspose_same _

end PairErrors
