/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairBest

/-!
# The sum of the pair errors and the least error for three states

The set of the pairs `(pairSum A, optError A)` for three weighted states with total trace one is a
quadrilateral. Two of its sides hold for every number of states and are elementary. The other two
come from the certificate for three states.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

section bounds

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {A : ι → Matrix d d 𝕜}

/-- **Lower bound.** The sum of the pair errors is at most `N / 2` times the error of every
measurement. For the pair `i, j` we use the test `(1 + E i - E j) / 2`. -/
theorem pairSum_le_optError [Nonempty ι] (hA : ∀ i, (A i).PosSemidef) :
    2 * pairSum A ≤ Fintype.card ι * optError A := by
  obtain ⟨E, hE, hopt⟩ := exists_optimal hA
  have h : ∀ p ∈ pairs ι, pairError (A p.1) (A p.2) ≤
      rtr (A p.1 * (1 - E p.1 + E p.2)) / 2 + rtr (A p.2 * (1 - E p.2 + E p.1)) / 2 := by
    intro p _
    have hM : IsTest ((1 / 2 : ℝ) • (1 + E p.1 - E p.2)) := by
      constructor
      · rw [add_sub_right_comm]
        exact ((hE.one_sub p.2).add (hE.posSemidef p.1)).smul (by norm_num)
      · have : 1 - (1 / 2 : ℝ) • (1 + E p.1 - E p.2) = (1 / 2 : ℝ) • (1 - E p.1 + E p.2) := by
          module
        rw [this]
        exact ((hE.one_sub p.1).add (hE.posSemidef p.2)).smul (by norm_num)
    refine (pairError_le (hA p.1) (hA p.2) hM).trans (le_of_eq ?_)
    simp only [testError, sub_sub_cancel, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
      mul_smul_comm, rtr_sub, rtr_add, rtr_smul]
    ring
  have h1 := sum_le_sum h
  rw [sum_pairs_symm fun i j => rtr (A i * (1 - E i + E j)) / 2] at h1
  have h2 : ∑ i, ∑ j, rtr (A i * (1 - E i + E j)) / 2 =
      Fintype.card ι * optError A / 2 + (∑ i, rtr (A i)) / 2 := by
    have : ∀ i, ∑ j, rtr (A i * (1 - E i + E j)) / 2 =
        Fintype.card ι * rtr (A i * (1 - E i)) / 2 + rtr (A i) / 2 := fun i => by
      rw [← sum_div]
      simp only [Matrix.mul_add, rtr_add, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [← rtr_sum, ← mul_sum, hE.sum_eq_one, Matrix.mul_one, add_div]
    simp only [this, sum_add_distrib, ← sum_div, ← mul_sum]
    rw [← hopt, measError]
  have h3 : ∑ i, rtr (A i * (1 - E i + E i)) / 2 = (∑ i, rtr (A i)) / 2 := by
    simp only [sub_add_cancel, Matrix.mul_one, ← sum_div]
  rw [h2, h3] at h1
  rw [pairSum]
  linarith

/-- Two of the states are enough for an upper bound. -/
lemma optError_le_pair (hA : ∀ i, (A i).PosSemidef) {i j : ι} (hij : i ≠ j) :
    optError A ≤ ∑ k, rtr (A k) - (rtr (A i) + rtr (A j)) + pairError (A i) (A j) := by
  rw [← sub_le_iff_le_add']
  refine le_pairError fun M hM => ?_
  let E : ι → Matrix d d 𝕜 := fun k => if k = i then M else if k = j then 1 - M else 0
  have hE : IsMeasurement E := by
    refine ⟨fun k => ?_, ?_⟩
    · simp only [E]; split_ifs
      exacts [hM.1, hM.2, PosSemidef.zero]
    · rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
        sum_eq_zero fun k hk => ?_]
      · simp [E, hij.symm]
      · have h1 := mem_erase.mp hk
        have h2 := mem_erase.mp h1.2
        simp [E, h1.1, h2.1]
  have h := optError_le hA hE
  have h1 : measError A E = ∑ k, rtr (A k) - rtr (A i * M) - rtr (A j * (1 - M)) := by
    simp only [measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib, sub_sub]
    congr 1
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      sum_eq_zero fun k hk => ?_]
    · simp [E, hij.symm, Matrix.mul_sub]
    · have h1 := mem_erase.mp hk
      have h2 := mem_erase.mp h1.2
      simp [E, h1.1, h2.1]
  rw [h1] at h
  simp only [testError, sub_sub_cancel, Matrix.mul_sub, Matrix.mul_one, rtr_sub] at h ⊢
  linarith

/-- **Elementary upper bound.** The best test of a random pair of states. -/
theorem optError_le_random_pair (hA : ∀ i, (A i).PosSemidef) :
    (Fintype.card ι * (Fintype.card ι - 1) : ℝ) * optError A ≤
      (Fintype.card ι - 1) * (Fintype.card ι - 2) * ∑ i, rtr (A i) + 2 * pairSum A := by
  have h := sum_le_sum fun p (hp : p ∈ pairs ι) =>
    optError_le_pair hA (ne_of_lt (mem_filter.mp hp).2 : p.1 ≠ p.2)
  have h1 := sum_pairs_symm fun i _ => rtr (A i)
  have h2 := sum_pairs_one (ι := ι)
  rw [sum_const, nsmul_eq_mul, mul_one] at h2
  simp only [sum_add_distrib (f := fun _ : ι × ι => _ - _), sum_sub_distrib, sum_const,
    nsmul_eq_mul, h2] at h
  rw [h1] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  rw [pairSum]
  linarith

end bounds

section sums

variable {ι d₁ d₂ 𝕜 : Type*} [Fintype ι] [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
  [RCLike 𝕜]

omit [DecidableEq d₁] [DecidableEq d₂] in
lemma rtr_fromBlocks_mul (A : Matrix d₁ d₁ 𝕜) (B : Matrix d₂ d₂ 𝕜)
    (M : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) 𝕜) :
    rtr (fromBlocks A 0 0 B * M) = rtr (A * M.toBlocks₁₁) + rtr (B * M.toBlocks₂₂) := by
  nth_rw 1 [← fromBlocks_toBlocks M]
  simp [fromBlocks_multiply, rtr, trace_fromBlocks]

omit [DecidableEq d₁] [DecidableEq d₂] in
lemma posSemidef_fromBlocks {A : Matrix d₁ d₁ 𝕜} {B : Matrix d₂ d₂ 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (fromBlocks A 0 0 B).PosSemidef := by
  classical
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h := posSemidef_conjTranspose_mul_self (fromBlocks R 0 0 S)
  simpa [fromBlocks_conjTranspose, fromBlocks_multiply, star_eq_conjTranspose] using h

omit [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] in
lemma toBlocks_posSemidef {M : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) 𝕜} (hM : M.PosSemidef) :
    M.toBlocks₁₁.PosSemidef ∧ M.toBlocks₂₂.PosSemidef :=
  ⟨hM.submatrix Sum.inl, hM.submatrix Sum.inr⟩

omit [Fintype d₁] [Fintype d₂] in
lemma one_sub_fromBlocks (M : Matrix d₁ d₁ 𝕜) (N : Matrix d₂ d₂ 𝕜) :
    1 - fromBlocks M 0 0 N = fromBlocks (1 - M) 0 0 (1 - N) := by
  rw [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp [sub_eq_add_neg]

omit [Fintype d₁] [Fintype d₂] in
lemma one_sub_toBlocks (M : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) 𝕜) :
    (1 - M).toBlocks₁₁ = 1 - M.toBlocks₁₁ ∧ (1 - M).toBlocks₂₂ = 1 - M.toBlocks₂₂ := by
  constructor <;> ext i j <;> simp [toBlocks₁₁, toBlocks₂₂, Matrix.one_apply]

/-- The pair error of a direct sum. -/
theorem pairError_fromBlocks {A₁ B₁ : Matrix d₁ d₁ 𝕜} {A₂ B₂ : Matrix d₂ d₂ 𝕜}
    (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hB₂ : B₂.PosSemidef) :
    pairError (fromBlocks A₁ 0 0 A₂) (fromBlocks B₁ 0 0 B₂) =
      pairError A₁ B₁ + pairError A₂ B₂ := by
  refine le_antisymm ?_ (le_pairError fun M hM => ?_)
  · rw [← sub_le_iff_le_add]
    refine le_pairError fun M hM => ?_
    rw [sub_le_comm]
    refine le_pairError fun N hN => ?_
    have hMN : IsTest (fromBlocks M 0 0 N) :=
      ⟨posSemidef_fromBlocks hM.1 hN.1, by
        rw [one_sub_fromBlocks]; exact posSemidef_fromBlocks hM.2 hN.2⟩
    have h := pairError_le (posSemidef_fromBlocks hA₁ hA₂) (posSemidef_fromBlocks hB₁ hB₂) hMN
    simp only [testError, sub_sub_cancel, one_sub_fromBlocks, rtr_fromBlocks_mul,
      toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂] at h ⊢
    linarith
  · have h1 := one_sub_toBlocks M
    have h2 := toBlocks_posSemidef hM.1
    have h3 := toBlocks_posSemidef hM.2
    rw [h1.1, h1.2] at h3
    have h4 := pairError_le hA₁ hB₁ (M := M.toBlocks₁₁) ⟨h2.1, h3.1⟩
    have h5 := pairError_le hA₂ hB₂ (M := M.toBlocks₂₂) ⟨h2.2, h3.2⟩
    simp only [testError, sub_sub_cancel, rtr_fromBlocks_mul, h1.1, h1.2] at h4 h5 ⊢
    linarith

/-- The least error of a direct sum. -/
theorem optError_fromBlocks [LinearOrder ι] [Nonempty ι] {A : ι → Matrix d₁ d₁ 𝕜} {B : ι → Matrix d₂ d₂ 𝕜}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef) :
    optError (fun i => fromBlocks (A i) 0 0 (B i)) = optError A + optError B := by
  refine le_antisymm ?_ (le_optError fun E hE => ?_)
  · rw [← sub_le_iff_le_add]
    refine le_optError fun E hE => ?_
    rw [sub_le_comm]
    refine le_optError fun F hF => ?_
    have hEF : IsMeasurement fun i => fromBlocks (E i) 0 0 (F i) := by
      refine ⟨fun i => posSemidef_fromBlocks (hE.posSemidef i) (hF.posSemidef i), ?_⟩
      rw [← fromBlocks_one, ← hE.sum_eq_one, ← hF.sum_eq_one]
      ext (i | i) (j | j) <;> simp [Matrix.sum_apply]
    have h := optError_le (fun i => posSemidef_fromBlocks (hA i) (hB i)) hEF
    simp only [measError, one_sub_fromBlocks, rtr_fromBlocks_mul, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₂₂, sum_add_distrib] at h ⊢
    linarith
  · have h1 : IsMeasurement fun i => (E i).toBlocks₁₁ :=
      ⟨fun i => (toBlocks_posSemidef (hE.posSemidef i)).1, by
        rw [← toBlocks_fromBlocks₁₁ (1 : Matrix d₁ d₁ 𝕜) 0 0 (1 : Matrix d₂ d₂ 𝕜), fromBlocks_one,
          ← hE.sum_eq_one]
        ext i j
        simp [Matrix.sum_apply, toBlocks₁₁]⟩
    have h2 : IsMeasurement fun i => (E i).toBlocks₂₂ :=
      ⟨fun i => (toBlocks_posSemidef (hE.posSemidef i)).2, by
        rw [← toBlocks_fromBlocks₂₂ (1 : Matrix d₁ d₁ 𝕜) 0 0 (1 : Matrix d₂ d₂ 𝕜), fromBlocks_one,
          ← hE.sum_eq_one]
        ext i j
        simp [Matrix.sum_apply, toBlocks₂₂]⟩
    have h3 := optError_le hA h1
    have h4 := optError_le hB h2
    simp only [measError, rtr_fromBlocks_mul, (one_sub_toBlocks _).1, (one_sub_toBlocks _).2,
      sum_add_distrib] at h3 h4 ⊢
    linarith

variable {d : Type*} [Fintype d] [DecidableEq d]

open scoped Pointwise in
lemma pairError_smul {a : ℝ} (ha : 0 ≤ a) (A B : Matrix d d 𝕜) :
    pairError (a • A) (a • B) = a * pairError A B := by
  rw [pairError, pairError, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg ha]
  congr 1
  ext r
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq, testError, smul_mul_assoc, rtr_smul, ← mul_add,
    smul_eq_mul]
  exact ⟨fun ⟨M, hM, h⟩ => ⟨_, ⟨M, hM, rfl⟩, h.symm⟩, fun ⟨_, ⟨M, hM, rfl⟩, h⟩ => ⟨M, hM, h.symm⟩⟩

open scoped Pointwise in
lemma optError_smul {a : ℝ} (ha : 0 ≤ a) (A : ι → Matrix d d 𝕜) :
    optError (fun i => a • A i) = a * optError A := by
  rw [optError, optError, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg ha]
  congr 1
  ext r
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq, measError, smul_mul_assoc, rtr_smul, ← mul_sum,
    smul_eq_mul]
  exact ⟨fun ⟨M, hM, h⟩ => ⟨_, ⟨M, hM, rfl⟩, h.symm⟩, fun ⟨_, ⟨M, hM, rfl⟩, h⟩ => ⟨M, hM, h.symm⟩⟩

end sums

/-- The pairs (sum of the pair errors, least error) of all families of `N` weighted states with total
trace one, in every finite dimension. -/
def errorRegion (N : ℕ) : Set (ℝ × ℝ) :=
  {x | ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (A : Fin N → Matrix D D ℂ),
    (∀ i, (A i).PosSemidef) ∧ ∑ i, rtr (A i) = 1 ∧ x = (pairSum A, optError A)}

/-- Direct sums with weights make the region convex. -/
theorem convex_errorRegion (N : ℕ) [NeZero N] : Convex ℝ (errorRegion N) := by
  rintro _ ⟨D₁, _, _, A, hA, hA1, rfl⟩ _ ⟨D₂, _, _, B, hB, hB1, rfl⟩ a b ha hb hab
  have hA' : ∀ i, (a • A i).PosSemidef := fun i => (hA i).smul ha
  have hB' : ∀ i, (b • B i).PosSemidef := fun i => (hB i).smul hb
  refine ⟨D₁ ⊕ D₂, inferInstance, inferInstance, fun i => fromBlocks (a • A i) 0 0 (b • B i),
    fun i => posSemidef_fromBlocks (hA' i) (hB' i), ?_, ?_⟩
  · have : ∀ i, rtr (fromBlocks (a • A i) 0 0 (b • B i)) = a * rtr (A i) + b * rtr (B i) := fun i => by
      rw [← rtr_smul, ← rtr_smul]; simp [rtr, trace_fromBlocks]
    simp only [this, sum_add_distrib, ← mul_sum, hA1, hB1, mul_one, hab]
  · simp only [optError_fromBlocks hA' hB', optError_smul ha, optError_smul hb, pairSum,
      pairError_fromBlocks (hA' _) (hA' _) (hB' _) (hB' _), pairError_smul ha, pairError_smul hb,
      sum_add_distrib, ← mul_sum]
    simp

/-- A family of numbers, as states in dimension one. -/
noncomputable def numberStates {N : ℕ} (w : Fin N → ℝ) (i : Fin N) : Matrix Unit Unit ℂ := w i • 1

section numbers

variable {N : ℕ} {w : Fin N → ℝ}

lemma rtr_numberStates_mul (i : Fin N) (M : Matrix Unit Unit ℂ) :
    rtr (numberStates w i * M) = w i * rtr M := by
  rw [numberStates, smul_mul_assoc, Matrix.one_mul, rtr_smul]

lemma numberStates_posSemidef (hw : ∀ i, 0 ≤ w i) (i : Fin N) : (numberStates w i).PosSemidef :=
  PosSemidef.one.smul (hw i)

lemma rtr_numberStates (i : Fin N) : rtr (numberStates w i) = w i := by
  simp [numberStates, rtr_one]

lemma pairError_numberStates (hw : ∀ i, 0 ≤ w i) {i j : Fin N} (hij : w i ≤ w j) :
    pairError (numberStates w i) (numberStates w j) = w i := by
  have hA := numberStates_posSemidef hw
  refine le_antisymm ?_ (le_pairError fun M hM => ?_)
  · have h := pairError_le (hA i) (hA j) isTest_zero
    simpa [testError, rtr_numberStates] using h
  · have h1 := rtr_nonneg hM.1
    have h2 : rtr (1 - M) = 1 - rtr M := by simp [rtr_one]
    rw [testError, sub_sub_cancel, rtr_numberStates_mul, rtr_numberStates_mul, h2]
    nlinarith

/-- In dimension one the best guess is the state of the largest weight. -/
lemma optError_numberStates (hw : ∀ i, 0 ≤ w i) {k : Fin N} (hk : ∀ i, w i ≤ w k) :
    optError (numberStates w) = ∑ i, w i - w k := by
  have hA := numberStates_posSemidef hw
  have : Nonempty (Fin N) := ⟨k⟩
  have h (E : Fin N → Matrix Unit Unit ℂ) :
      measError (numberStates w) E = ∑ i, w i - ∑ i, w i * rtr (E i) := by
    simp [measError, rtr_numberStates_mul, rtr_numberStates, mul_sub]
  refine le_antisymm ?_ (le_optError fun E hE => ?_)
  · have hE : IsMeasurement (Pi.single k 1 : Fin N → Matrix Unit Unit ℂ) := by
      refine ⟨fun i => ?_, by simp⟩
      obtain rfl | hi := eq_or_ne i k
      · simpa using PosSemidef.one
      · simpa [hi] using PosSemidef.zero
    refine (optError_le hA hE).trans_eq ?_
    have h1 : ∀ i, w i * rtr ((Pi.single k 1 : Fin N → Matrix Unit Unit ℂ) i) =
        if i = k then w i else 0 := fun i => by
      obtain rfl | hi := eq_or_ne i k
      · simp [rtr_one]
      · simp [hi]
    simp [h, h1]
  · rw [h, sub_le_sub_iff_left]
    have h1 : ∑ i, rtr (E i) = 1 := by rw [← rtr_sum, hE.sum_eq_one, rtr_one]; simp
    calc ∑ i, w i * rtr (E i) ≤ ∑ i, w k * rtr (E i) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hk i) (rtr_nonneg (hE.posSemidef i))
      _ = w k := by rw [← mul_sum, h1, mul_one]

end numbers

/-- Three numbers in increasing order. -/
lemma mem_errorRegion_numbers {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : a + b + c = 1) : (2 * a + b, a + b) ∈ errorRegion 3 := by
  have hw : ∀ i, 0 ≤ ![a, b, c] i := by
    intro i; fin_cases i <;> simp <;> linarith
  refine ⟨Unit, inferInstance, inferInstance, numberStates ![a, b, c],
    numberStates_posSemidef hw, ?_, ?_⟩
  · simp [rtr_numberStates, Fin.sum_univ_three, h1]
  · have hp : pairs (Fin 3) = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [optError_numberStates hw (k := 2) (by intro i; fin_cases i <;> simp <;> linarith), pairSum,
      hp, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      pairError_numberStates hw (by simpa using hab),
      pairError_numberStates hw (by simpa using hab.trans hbc),
      pairError_numberStates hw (by simpa using hbc)]
    simp [Fin.sum_univ_three]
    ring

/-- The inequalities between the sum of the pair errors and the least error for three states. -/
theorem optError_three_bounds {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
    {A : Fin 3 → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) (h1 : ∑ i, rtr (A i) = 1) :
    2 * pairSum A / 3 ≤ optError A ∧ optError A ≤ min ((4 + 2 * √3) / 3 * pairSum A)
      (min ((5 - √3) / 12 + (1 + √3) / 6 * pairSum A) ((1 + pairSum A) / 3)) := by
  have b1 := optError_three hA
  have b2 := optError_three_upper hA
  have b3 := optError_le_random_pair hA
  have b4 := pairSum_le_optError hA
  rw [simplexConst_three] at b1
  simp only [h1, Fintype.card_fin] at b2 b3 b4
  push_cast at b3 b4
  exact ⟨by linarith, le_min b1 (le_min (by linarith) (by linarith))⟩

/-- The points that satisfy the four inequalities are in the convex hull of the four vertices. -/
lemma mem_quadrilateral {p e : ℝ} (b4 : 2 * p / 3 ≤ e) (b : e ≤ min ((4 + 2 * √3) / 3 * p)
    (min ((5 - √3) / 12 + (1 + √3) / 6 * p) ((1 + p) / 3))) :
    (p, e) ∈ convexHull ℝ ({(0, 0), (1 - √3 / 2, 1 / 3), (1 / 2, 1 / 2), (1, 2 / 3)} : Set (ℝ × ℝ)) := by
  rw [le_min_iff, le_min_iff] at b
  obtain ⟨b1, b2, b3⟩ := b
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h17 : 17 / 10 < √3 := by rw [Real.lt_sqrt] <;> norm_num
  set S : Set (ℝ × ℝ) := {(0, 0), (1 - √3 / 2, 1 / 3), (1 / 2, 1 / 2), (1, 2 / 3)} with hS
  have key (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 1)
      (hp : p = a * (1 - √3 / 2) + b * (1 / 2) + c) (he : e = a / 3 + b / 2 + c * (2 / 3)) :
      (p, e) ∈ convexHull ℝ S := by
    have h := (convex_convexHull ℝ S).sum_mem (t := univ) (w := ![1 - a - b - c, a, b, c])
      (z := ![(0, 0), (1 - √3 / 2, 1 / 3), (1 / 2, 1 / 2), (1, 2 / 3)])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four]; ring)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp [hS])
    convert h using 1
    ext
    · simp [Fin.sum_univ_four, hp]
    · simp [Fin.sum_univ_four, he]; ring
  obtain h | h := le_total p e
  · have c1 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ (6 * √3 - 3) / 11)
    have c2 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ (30 + 6 * √3) / 11)
    refine key ((e - p) * ((18 * √3 + 24) / 11)) (2 * (p - (e - p) * ((6 * √3 - 3) / 11))) 0
      (mul_nonneg (by linarith) (by positivity)) ?_ le_rfl ?_ ?_ ?_
    · linear_combination 2 * c1 + 8 / 11 * p * h3
    · linear_combination c2 + (p / 11 - 1 / 22) * h3
    · linear_combination 9 / 11 * (e - p) * h3
    · ring
  · exact key 0 (2 * (3 * e - 2 * p)) (3 * (p - e)) le_rfl (by linarith) (by linarith)
      (by linarith) (by ring) (by ring)

/-- **Three states: every possible pair of errors.** The pairs (sum of the pair errors, least error)
form the quadrilateral with these four vertices. -/
theorem errorRegion_three : errorRegion 3 =
    convexHull ℝ {(0, 0), (1 - √3 / 2, 1 / 3), (1 / 2, 1 / 2), (1, 2 / 3)} := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_errorRegion 3))
  · rintro _ ⟨D, _, _, A, hA, h1, rfl⟩
    exact mem_quadrilateral (optError_three_bounds hA h1).1 (optError_three_bounds hA h1).2
  · rintro x (rfl | rfl | rfl | rfl)
    · simpa using mem_errorRegion_numbers (a := 0) (b := 0) (c := 1) le_rfl le_rfl (by norm_num)
        (by norm_num)
    · have h := optError_trine ℂ
      have hA : ∀ i, (frameStates (realVec ℂ trine) i).PosSemidef := fun _ =>
        (posSemidef_vecMulVec_self_star _).smul (by positivity)
      refine ⟨Fin 2, inferInstance, inferInstance, _, hA, ?_, ?_⟩
      · refine sum_rtr_frameStates fun i => ?_
        have h4 : (√3 : ℂ) * √3 = 3 := by exact_mod_cast congrArg ((↑) : ℝ → ℂ) h3
        fin_cases i <;> simp [realVec, trine, dotProduct, Fin.sum_univ_two] <;>
          linear_combination h4 / 4
      · rw [h.1, Prod.mk.injEq]
        refine ⟨?_, rfl⟩
        have h2 := h.2
        rw [simplexConst_three] at h2
        linear_combination (-(3 * (1 - √3 / 2))) * h2 - pairSum (frameStates (realVec ℂ trine)) * h3
    · convert mem_errorRegion_numbers (a := 0) (b := 1 / 2) (c := 1 / 2) le_rfl (by norm_num) le_rfl
        (by norm_num) using 1
      norm_num
    · convert mem_errorRegion_numbers (a := 1 / 3) (b := 1 / 3) (c := 1 / 3) (by norm_num) le_rfl
        le_rfl (by norm_num) using 1
      norm_num

/-- The same quadrilateral, given by the four inequalities. -/
theorem mem_errorRegion_three_iff {p e : ℝ} : (p, e) ∈ errorRegion 3 ↔
    2 * p / 3 ≤ e ∧ e ≤ min ((4 + 2 * √3) / 3 * p)
      (min ((5 - √3) / 12 + (1 + √3) / 6 * p) ((1 + p) / 3)) := by
  refine ⟨?_, fun h => errorRegion_three ▸ mem_quadrilateral h.1 h.2⟩
  rintro ⟨D, _, _, A, hA, h1, h⟩
  rw [Prod.mk.injEq] at h
  rw [h.1, h.2]
  exact optError_three_bounds hA h1

end PairErrors
