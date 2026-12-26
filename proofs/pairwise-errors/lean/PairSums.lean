/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairTrace

/-!
# One pair and the sum over all pairs

The inequality for one pair of states, summed over the pairs with the weights `T⁻¹`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The pairs `(i, j)` with `i < j`. -/
def pairs (ι : Type*) [Fintype ι] [LinearOrder ι] : Finset (ι × ι) :=
  univ.filter fun p => p.1 < p.2

/-- The sum of the least errors over all pairs `i < j`. -/
noncomputable def pairSum (A : ι → Matrix d d 𝕜) : ℝ :=
  ∑ p ∈ pairs ι, pairError (A p.1) (A p.2)

lemma sum_pairs_symm (g : ι → ι → ℝ) :
    ∑ p ∈ pairs ι, (g p.1 p.2 + g p.2 p.1) = ∑ i, ∑ j, g i j - ∑ i, g i i := by
  have h1 : ∑ p ∈ pairs ι, g p.2 p.1 =
      ∑ p ∈ (univ : Finset (ι × ι)).filter (fun p => p.2 < p.1), g p.1 p.2 := by
    refine sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_ <;>
      simp [pairs]
  have h2 : ∑ i, g i i = ∑ p ∈ (univ : Finset (ι × ι)).filter (fun p => p.1 = p.2), g p.1 p.2 := by
    refine sum_bij' (fun i _ => (i, i)) (fun p _ => p.1) ?_ ?_ ?_ ?_ ?_ <;> simp
  rw [sum_add_distrib, h1, h2, ← Fintype.sum_prod_type', pairs]
  rw [eq_sub_iff_add_eq, ← sum_filter_add_sum_filter_not univ (fun p : ι × ι => p.1 < p.2)
    (fun p => g p.1 p.2), add_assoc]
  congr 1
  rw [← sum_filter_add_sum_filter_not (univ.filter fun p : ι × ι => ¬ p.1 < p.2)
    (fun p => p.2 < p.1) (fun p => g p.1 p.2), filter_filter, filter_filter]
  congr 1 <;> refine sum_congr (filter_congr fun p _ => ?_) fun _ _ => rfl
  · exact ⟨fun h => ⟨h.not_gt, h⟩, fun h => h.2⟩
  · exact ⟨fun h => by simp [h], fun h => le_antisymm (not_lt.mp h.2) (not_lt.mp h.1)⟩

omit [Fintype ι] [LinearOrder ι] in
omit [Fintype d] in
lemma isTest_zero : IsTest (0 : Matrix d d 𝕜) := ⟨PosSemidef.zero, by simpa using PosSemidef.one⟩

omit [Fintype ι] [LinearOrder ι] in
lemma le_pairError {A B : Matrix d d 𝕜} {r : ℝ}
    (h : ∀ M : Matrix d d 𝕜, IsTest M → r ≤ testError A B M) : r ≤ pairError A B :=
  le_csInf ⟨_, 0, isTest_zero, rfl⟩ (by rintro _ ⟨M, hM, rfl⟩; exact h M hM)

omit [Fintype ι] [LinearOrder ι] in
lemma rtr_mul_nonneg {A B : Matrix d d 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ rtr (A * B) := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [star_eq_conjTranspose] at hR
  rw [hR, Matrix.mul_assoc, rtr_mul_comm]
  exact rtr_nonneg (hB.mul_mul_conjTranspose_same R)

omit [Fintype ι] [LinearOrder ι] in
lemma testError_nonneg {A B M : Matrix d d 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hM : IsTest M) : 0 ≤ testError A B M :=
  add_nonneg (rtr_mul_nonneg hA hM.2) (rtr_mul_nonneg hB (by simpa using hM.1))

omit [Fintype ι] [LinearOrder ι] in
lemma pairError_le {A B M : Matrix d d 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hM : IsTest M) : pairError A B ≤ testError A B M :=
  csInf_le ⟨0, by rintro _ ⟨M, hM, rfl⟩; exact testError_nonneg hA hB hM⟩ ⟨M, hM, rfl⟩

omit [Fintype ι] [LinearOrder ι] in
lemma pairError_nonneg {A B : Matrix d d 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ pairError A B := le_pairError fun _ hM => testError_nonneg hA hB hM

omit [Fintype ι] [LinearOrder ι] in
/-- Guessing gives error at most half of the total weight. -/
lemma pairError_le_half {A B : Matrix d d 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    pairError A B ≤ (rtr A + rtr B) / 2 := by
  have h : IsTest ((1 / 2 : ℝ) • (1 : Matrix d d 𝕜)) := by
    have h1 : ((1 / 2 : ℝ) • (1 : Matrix d d 𝕜)).PosSemidef := PosSemidef.one.smul (by norm_num)
    refine ⟨h1, ?_⟩
    have : (1 : Matrix d d 𝕜) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
      rw [sub_eq_iff_eq_add, ← add_smul]; norm_num
    rwa [this]
  refine (pairError_le hA hB h).trans (le_of_eq ?_)
  rw [testError, sub_sub_cancel, mul_sub]
  simp only [mul_smul_comm, Matrix.mul_one, rtr_sub, rtr_smul]
  ring

/-- The measurement used in the proof. -/
noncomputable def quadMeas (A : ι → Matrix d d 𝕜) (T : Matrix d d 𝕜) (i : ι) : Matrix d d 𝕜 :=
  T⁻¹ * (A i * A i) * T⁻¹

section posDef

variable {A : ι → Matrix d d 𝕜} {T : Matrix d d 𝕜}

omit [LinearOrder ι] in
lemma isMeasurement_quadMeas (hA : ∀ i, (A i).PosSemidef) (hT : T.PosDef)
    (hTA : T * T = ∑ i, A i * A i) : IsMeasurement (quadMeas A T) := by
  have hu : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT.isUnit
  refine ⟨fun i => ?_, ?_⟩
  · have h := posSemidef_conjTranspose_mul_self (A i * T⁻¹)
    rw [conjTranspose_mul, hT.inv.isHermitian.eq, (hA i).isHermitian.eq] at h
    simpa only [quadMeas, Matrix.mul_assoc] using h
  · simp only [quadMeas]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hTA, ← Matrix.mul_assoc, nonsing_inv_mul T hu,
      Matrix.one_mul, mul_nonsing_inv T hu]

omit [Fintype ι] [LinearOrder ι] in
/-- The lower bound for one pair. -/
lemma pair_bound (hA : ∀ i, (A i).PosSemidef) (hT : T.PosDef) {a : ℝ} (ha : 0 < a) (β : ℝ)
    (i j : ι) :
    β * (rtr (A i * T⁻¹ * A j) + rtr (A j * T⁻¹ * A i)) ≤ pairError (A i) (A j)
      + (1 - a) ^ 2 / (4 * a) * (rtr (A i) + rtr (A j))
      + a * β ^ 2 * (rtr (A i * quadMeas A T j) + rtr (A j * quadMeas A T i)) := by
  have hTi : T⁻¹ᴴ = T⁻¹ := hT.inv.isHermitian.eq
  have fac (k : ι) : ∃ P : Matrix d d 𝕜, A k = P * Pᴴ := by
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA k).nonneg
    exact ⟨Rᴴ, by rw [hR, star_eq_conjTranspose, conjTranspose_conjTranspose]⟩
  obtain ⟨P, hP⟩ := fac i
  obtain ⟨Q, hQ⟩ := fac j
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  refine le_pairError fun M hM => ?_
  have h := test_lower ha P Q (β • (Pᴴ * T⁻¹ * Q)) hM
  rw [← hP, ← hQ] at h
  have hs : rtr (A i * T⁻¹ * A j) = rtr (A j * T⁻¹ * A i) := by
    rw [← rtr_conjTranspose]
    simp only [conjTranspose_mul, hTi, (hA i).isHermitian.eq, (hA j).isHermitian.eq,
      Matrix.mul_assoc]
  have e1 : rtr ((β • (Pᴴ * T⁻¹ * Q))ᴴ * Pᴴ * Q) = β * rtr (A j * T⁻¹ * A i) := by
    rw [hP, hQ, conjTranspose_smul, star_trivial, smul_mul_assoc, smul_mul_assoc, rtr_smul]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hTi]
    rw [rtr_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : nsq (P * (β • (Pᴴ * T⁻¹ * Q))) = β ^ 2 * rtr (A j * quadMeas A T i) := by
    have : P * (β • (Pᴴ * T⁻¹ * Q)) = β • (A i * T⁻¹ * Q) := by
      rw [mul_smul_comm, hP]; simp only [Matrix.mul_assoc]
    rw [this, nsq_comm, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, rtr_smul,
      rtr_smul, conjTranspose_mul, conjTranspose_mul, hTi, (hA i).isHermitian.eq, quadMeas]
    have : A i * T⁻¹ * Q * (Qᴴ * (T⁻¹ * A i)) = A i * T⁻¹ * (A j * (T⁻¹ * A i)) := by
      rw [hQ]; simp only [Matrix.mul_assoc]
    rw [this, rtr_mul_comm, rtr_mul_comm (A j)]
    have : A j * (T⁻¹ * A i) * (A i * T⁻¹) = A j * (T⁻¹ * (A i * A i) * T⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [this, rtr_mul_comm]; ring
  have e3 : nsq (Q * (β • (Pᴴ * T⁻¹ * Q))ᴴ) = β ^ 2 * rtr (A i * quadMeas A T j) := by
    have : Q * (β • (Pᴴ * T⁻¹ * Q))ᴴ = β • (A j * T⁻¹ * P) := by
      rw [conjTranspose_smul, star_trivial, mul_smul_comm, hQ]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hTi, Matrix.mul_assoc]
    rw [this, nsq_comm, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, rtr_smul,
      rtr_smul, conjTranspose_mul, conjTranspose_mul, hTi, (hA j).isHermitian.eq, quadMeas]
    have : A j * T⁻¹ * P * (Pᴴ * (T⁻¹ * A j)) = A j * T⁻¹ * (A i * (T⁻¹ * A j)) := by
      rw [hP]; simp only [Matrix.mul_assoc]
    rw [this, rtr_mul_comm, rtr_mul_comm (A i)]
    have : A i * (T⁻¹ * A j) * (A j * T⁻¹) = A i * (T⁻¹ * (A j * A j) * T⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [this, rtr_mul_comm]; ring
  have e4 : nsq P = rtr (A i) := by rw [nsq_comm, hP]
  have e5 : nsq Q = rtr (A j) := by rw [nsq_comm, hQ]
  rw [e1, e2, e3, e4, e5] at h
  rw [hs]
  linarith

/-- Sum of the bounds over all pairs. -/
lemma sum_bound (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1) (hT : T.PosDef)
    (hTA : T * T = ∑ i, A i * A i) {a : ℝ} (ha : 0 < a) (β : ℝ) :
    β * (rtr ((∑ i, A i) * T⁻¹ * ∑ i, A i) - rtr T) ≤ pairSum A
      + (1 - a) ^ 2 / (4 * a) * (Fintype.card ι - 1)
      + a * β ^ 2 * measError A (quadMeas A T) := by
  have hu : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT.isUnit
  have h := sum_le_sum fun p (_ : p ∈ pairs ι) => pair_bound hA hT ha β p.1 p.2
  simp only [sum_add_distrib (f := fun p : ι × ι => _ + _), sum_add_distrib, ← mul_sum] at h
  have s1 := sum_pairs_symm fun i j => rtr (A i * T⁻¹ * A j)
  have s2 := sum_pairs_symm fun i _ => rtr (A i)
  have s3 := sum_pairs_symm fun i j => rtr (A i * quadMeas A T j)
  simp only [sum_add_distrib] at s1 s2 s3
  rw [s1, s2, s3] at h
  have t1 : ∑ i, ∑ j, rtr (A i * T⁻¹ * A j) = rtr ((∑ i, A i) * T⁻¹ * ∑ i, A i) := by
    simp only [← rtr_sum, ← mul_sum, ← sum_mul]
  have t2 : ∑ i, rtr (A i * T⁻¹ * A i) = rtr T := by
    have : ∀ i, rtr (A i * T⁻¹ * A i) = rtr (T⁻¹ * (A i * A i)) := fun i => by
      rw [Matrix.mul_assoc, rtr_mul_comm, Matrix.mul_assoc]
    simp only [this, ← rtr_sum, ← mul_sum]
    rw [← hTA, ← Matrix.mul_assoc, nonsing_inv_mul T hu, Matrix.one_mul]
  have t3 : ∑ i, ∑ _j : ι, rtr (A i) = Fintype.card ι := by
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, h1, mul_one]
  have t4 : ∑ i, ∑ j, rtr (A i * quadMeas A T j) - ∑ i, rtr (A i * quadMeas A T i) =
      measError A (quadMeas A T) := by
    simp only [← rtr_sum, ← mul_sum, (isMeasurement_quadMeas hA hT hTA).sum_eq_one, measError,
      Matrix.mul_sub, Matrix.mul_one, sum_sub_distrib, rtr_sub]
  rw [t1, t2, t3, t4, h1] at h
  exact h

end posDef

end PairErrors
