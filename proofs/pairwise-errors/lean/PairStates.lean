/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairBlock
import PairDuality
import PairSupport

/-!
# The block form of a family of weighted states

For every family `A i` of positive semidefinite matrices there are roots `a i`, positive semidefinite
weights `D i` and a positive semidefinite block matrix `X` with unit diagonal blocks, such that the
products `(a i)ᴴ a j` are the blocks of `X D X` and the least error is `tr (X D X) - tr D`. The proof
uses an optimal measurement and the dual matrix. General lemmas on blocks are in `PairBlock`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-! ### The trace and block diagonal matrices -/

omit [DecidableEq ι] [DecidableEq d] in
/-- The trace is the sum of the traces of the diagonal blocks. -/
lemma rtr_eq_sum_block (Y : Matrix (d × ι) (d × ι) 𝕜) : rtr Y = ∑ i, rtr (block Y i i) := by
  simp only [rtr, Matrix.trace, diag_apply, Fintype.sum_prod_type_right, map_sum, block]

/-- A block diagonal matrix with positive semidefinite blocks is positive semidefinite. -/
lemma posSemidef_blockDiagonal {D : ι → Matrix d d 𝕜} (hD : ∀ i, (D i).PosSemidef) :
    (blockDiagonal D : Matrix (d × ι) (d × ι) 𝕜).PosSemidef := by
  choose R hR using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hD i).nonneg
  have h : (blockDiagonal D : Matrix (d × ι) (d × ι) 𝕜) = (blockDiagonal R)ᴴ * blockDiagonal R := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    exact congrArg _ (funext hR)
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-! ### The states -/

/-- `C Cᴴ ≤ 1` implies `Cᴴ C ≤ 1`. -/
lemma one_sub_conjTranspose_mul {C : Matrix d d 𝕜} (h : (1 - C * Cᴴ).PosSemidef) :
    (1 - Cᴴ * C).PosSemidef := by
  have h1 := posSemidef_conjTranspose_mul_self (1 - Cᴴ * C)
  have h2 := h.conjTranspose_mul_mul_same C
  have e : (1 - Cᴴ * C)ᴴ * (1 - Cᴴ * C) + Cᴴ * (1 - C * Cᴴ) * C = 1 - Cᴴ * C := by
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [← e]
  exact h1.add h2

/-- The block matrix with the blocks `(c i)ᴴ c j` off the diagonal and `1` on the diagonal. -/
def gramOne (c : ι → Matrix d d 𝕜) : Matrix (d × ι) (d × ι) 𝕜 :=
  fun p q => (if p.2 = q.2 then 1 else (c p.2)ᴴ * c q.2) p.1 q.1

omit [Fintype ι] in
lemma block_gramOne (c : ι → Matrix d d 𝕜) (i j : ι) :
    block (gramOne c) i j = if i = j then 1 else (c i)ᴴ * c j := rfl

lemma gramOne_posSemidef {c : ι → Matrix d d 𝕜} (hc : ∀ i, (1 - (c i)ᴴ * c i).PosSemidef) :
    (gramOne c).PosSemidef := by
  let F : Matrix d (d × ι) 𝕜 := fun s q => c q.2 s q.1
  have h : gramOne c = Fᴴ * F + blockDiagonal fun i => 1 - (c i)ᴴ * c i := by
    ext ⟨s, i⟩ ⟨t, j⟩
    have e : (Fᴴ * F) (s, i) (t, j) = ((c i)ᴴ * c j) s t := rfl
    rw [Matrix.add_apply, e, blockDiagonal_apply, gramOne]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  rw [h]
  exact (posSemidef_conjTranspose_mul_self F).add (posSemidef_blockDiagonal hc)

/-- A product of positive semidefinite matrices with trace zero is zero. -/
lemma mul_eq_zero_of_rtr {P Q : Matrix d d 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : rtr (P * Q) = 0) : P * Q = 0 := by
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  rw [star_eq_conjTranspose] at hU hV
  have h1 : nsq (U * Vᴴ) = 0 := by
    rw [← h, nsq, hU, hV, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      rtr_mul_comm]
    simp only [Matrix.mul_assoc]
  calc P * Q = Uᴴ * (U * Vᴴ) * V := by rw [hU, hV]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [nsq_eq_zero h1, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq ι] in
/-- Complementary slackness: `A i E i = L E i` for an optimal measurement `E` and a dual matrix `L`. -/
lemma exists_optimal_dual [Nonempty ι] {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) :
    ∃ (E : ι → Matrix d d 𝕜) (L : Matrix d d 𝕜), IsMeasurement E ∧ (∀ i, (L - A i).PosSemidef) ∧
      (∀ i, A i * E i = L * E i) ∧ optError A = ∑ i, rtr (A i) - ∑ i, rtr (A i * E i) := by
  obtain ⟨E, hE, hopt⟩ := exists_optimal hA
  obtain ⟨L, hL, hLt⟩ := exists_dual hA
  have hs : optError A = ∑ i, rtr (A i) - ∑ i, rtr (A i * E i) := by
    rw [← hopt]; simp only [measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib]
  refine ⟨E, L, hE, hL, fun i => ?_, hs⟩
  have h0 : ∑ i, rtr ((L - A i) * E i) = 0 := by
    simp only [Matrix.sub_mul, rtr_sub, sum_sub_distrib]
    rw [← rtr_sum, ← Matrix.mul_sum, hE.sum_eq_one, Matrix.mul_one, hLt, hs]; ring
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => rtr_mul_nonneg (hL i) (hE.posSemidef i)).mp h0 i
    (mem_univ i)
  have h2 : (L - A i) * E i = 0 := mul_eq_zero_of_rtr (hL i) (hE.posSemidef i) h1
  rw [Matrix.sub_mul, sub_eq_zero] at h2
  exact h2.symm

/-- The inverse root `R` of `L` on the support of `L` and the projection `P` on the support. -/
lemma exists_support {L : Matrix d d 𝕜} (hL : L.PosSemidef) :
    ∃ R P : Matrix d d 𝕜, Rᴴ = R ∧ R * L * R = P ∧ (1 - P).PosSemidef ∧ L * P = L ∧
      R * R * L = P ∧ L * (R * R) = P := by
  obtain ⟨hR, P, hP, hPP, hPL, hPR⟩ := invSqrt_spec hL
  set R := invSqrt L
  have hRH := hR.isHermitian.eq
  have hLH := hL.isHermitian.eq
  have hPH : Pᴴ = P := by rw [← hP]; simp only [conjTranspose_mul, hRH, hLH, Matrix.mul_assoc]
  have hLP : L * P = L := by
    have := congrArg conjTranspose hPL
    rwa [conjTranspose_mul, hPH, hLH] at this
  have hRP : R * P = R := by
    have := congrArg conjTranspose hPR
    rwa [conjTranspose_mul, hPH, hRH] at this
  have h1 : R * R * L = P := by
    calc R * R * L = R * R * (L * P) := by rw [hLP]
      _ = R * (R * L * R) * L * R := by rw [← hP]; simp only [Matrix.mul_assoc]
      _ = P := by rw [hP, hRP, hP]
  have h2 : L * (R * R) = P := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_mul, hPH, hLH, hRH] at this
  refine ⟨R, P, hRH, hP, posSemidef_of_proj (by simp [hPH]) ?_, hLP, h1, h2⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]; simp

/-- If `a² ≤ L` then the support projection `P` of `L` fixes `a`. -/
lemma mul_support {L P a : Matrix d d 𝕜} (ha : aᴴ = a) (h : (L - a * a).PosSemidef)
    (hLP : L * P = L) : a * P = a := by
  have h0 : L * (1 - P) = 0 := by rw [Matrix.mul_sub, hLP, Matrix.mul_one, sub_self]
  have h1 : (a * (1 - P))ᴴ * (a * (1 - P)) + (1 - P)ᴴ * (L - a * a) * (1 - P) = 0 := by
    calc _ = (1 - P)ᴴ * (L * (1 - P)) := by
          rw [conjTranspose_mul, ha, Matrix.mul_sub _ L, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]; abel
      _ = 0 := by rw [h0, Matrix.mul_zero]
  have h2 : (a * (1 - P))ᴴ * (a * (1 - P)) = 0 := by
    refine le_antisymm ?_ (posSemidef_conjTranspose_mul_self _).nonneg
    rw [eq_neg_of_add_eq_zero_left h1]
    exact neg_nonpos.mpr (h.conjTranspose_mul_mul_same _).nonneg
  have h3 := conjTranspose_mul_self_eq_zero.mp h2
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h3
  exact h3.symm

/-- **The block form.** `a i` are roots of the states, `X` has unit diagonal blocks, and the products
`(a i)ᴴ a j` and the least error are functions of `X` and the weights `D i`. -/
theorem exists_blockForm [Nonempty ι] {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) :
    ∃ (a D : ι → Matrix d d 𝕜) (X : Matrix (d × ι) (d × ι) 𝕜),
      (∀ i, a i * (a i)ᴴ = A i) ∧ (∀ i, (D i).PosSemidef) ∧ X.PosSemidef ∧ (∀ i, block X i i = 1) ∧
      (∀ i j, (a i)ᴴ * a j = block (X * blockDiagonal D * X) i j) ∧
      optError A = ∑ i, rtr (block (X * blockDiagonal D * X) i i) - ∑ i, rtr (D i) := by
  obtain ⟨E, L, hE, hL, hAE, hopt⟩ := exists_optimal_dual hA
  have hL0 : L.PosSemidef := by
    have := (hL (Classical.arbitrary ι)).add (hA (Classical.arbitrary ι))
    rwa [sub_add_cancel] at this
  obtain ⟨R, P, hRH, hP, hP1, hLP, hRRL, hLRR⟩ := exists_support hL0
  let a : ι → Matrix d d 𝕜 := fun i => CFC.sqrt (A i)
  have ha (i : ι) : (a i)ᴴ = a i := (CFC.sqrt_nonneg (A i)).posSemidef.isHermitian.eq
  have haa (i : ι) : a i * a i = A i := CFC.sqrt_mul_sqrt_self _ (hA i).nonneg
  have haP (i : ι) : a i * P = a i := mul_support (ha i) (by rw [haa]; exact hL i) hLP
  have hPa (i : ι) : P * a i = a i := by
    have hPH : Pᴴ = P := by
      rw [← hP]; simp only [conjTranspose_mul, hRH, hL0.isHermitian.eq, Matrix.mul_assoc]
    have := congrArg conjTranspose (haP i)
    rwa [conjTranspose_mul, hPH, ha] at this
  have hEA (i : ι) : E i * A i = E i * L := by
    have := congrArg conjTranspose (hAE i)
    rwa [conjTranspose_mul, conjTranspose_mul, (hA i).isHermitian.eq, hL0.isHermitian.eq,
      (hE.posSemidef i).isHermitian.eq] at this
  let c : ι → Matrix d d 𝕜 := fun i => R * a i
  have hcc (i j : ι) : (c i)ᴴ * c j = a i * (R * R) * a j := by
    simp only [c, conjTranspose_mul, hRH, ha, Matrix.mul_assoc]
  have hc (i : ι) : (1 - (c i)ᴴ * c i).PosSemidef := by
    refine one_sub_conjTranspose_mul ?_
    have h1 := (hL i).conjTranspose_mul_mul_same R
    have e : 1 - c i * (c i)ᴴ = (1 - P) + Rᴴ * (L - A i) * R := by
      simp only [c, conjTranspose_mul, hRH, ha, ← haa, ← hP, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc]
      abel
    rw [e]
    exact hP1.add h1
  let D : ι → Matrix d d 𝕜 := fun i => a i * E i * a i
  have hD (i : ι) : (D i).PosSemidef := by
    have := (hE.posSemidef i).conjTranspose_mul_mul_same (a i)
    rwa [ha] at this
  have k1 (i l : ι) : block (gramOne c) i l * D l = a i * E l * a l := by
    rw [block_gramOne]
    split_ifs with h
    · rw [h, Matrix.one_mul]
    · calc (c i)ᴴ * c l * D l = a i * (R * R) * (a l * a l * E l) * a l := by
            rw [hcc]; simp only [D, Matrix.mul_assoc]
        _ = a i * (R * R * L) * E l * a l := by rw [haa, hAE]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hRRL, haP]
  have k2 (i l j : ι) : a i * E l * a l * block (gramOne c) l j = a i * E l * a j := by
    rw [block_gramOne]
    split_ifs with h
    · rw [h, Matrix.mul_one]
    · calc a i * E l * a l * ((c l)ᴴ * c j) = a i * (E l * (a l * a l)) * (R * R) * a j := by
            rw [hcc]; simp only [Matrix.mul_assoc]
        _ = a i * E l * (L * (R * R) * a j) := by rw [haa, hEA]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLRR, hPa]
  have hG (i j : ι) : (a i)ᴴ * a j = block (gramOne c * blockDiagonal D * gramOne c) i j := by
    rw [block_mul_blockDiagonal_mul]
    simp only [k1, k2]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hE.sum_eq_one, Matrix.mul_one, ha]
  refine ⟨a, D, gramOne c, fun i => by rw [ha, haa], hD, gramOne_posSemidef hc,
    fun i => by simp [block_gramOne], hG, ?_⟩
  rw [hopt]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [← hG, ha, haa]
  · refine sum_congr rfl fun i _ => ?_
    rw [← haa, Matrix.mul_assoc, rtr_mul_comm]

end PairErrors
