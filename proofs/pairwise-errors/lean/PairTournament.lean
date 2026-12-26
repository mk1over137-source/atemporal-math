/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairRegionAll
import PairHelstrom

/-!
# Measurements from tests for the pairs

For `N ≥ 2` outcomes let a test `F i j` be given for every pair, with `F i j + F j i = 1`. Then one
measurement `M` satisfies `M i ≥ 1 - C * ∑ j ≠ i, F i j` for all `i`, where `C = (1 + √(1 - 2 / N))²`.
No smaller constant has this property for all tests.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder Pointwise

namespace PairErrors

section general

variable {ι d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

omit [Fintype ι] [DecidableEq d] in
/-- A Hermitian matrix with `Re tr (A P) ≥ 0` for all positive semidefinite `P` is positive
semidefinite. -/
lemma posSemidef_of_rtr_mul_nonneg {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (h : ∀ P : Matrix d d 𝕜, P.PosSemidef → 0 ≤ rtr (A * P)) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => ?_
  refine RCLike.nonneg_iff.mpr ⟨?_, hA.im_star_dotProduct_mulVec_self x⟩
  have h1 := h _ (posSemidef_vecMulVec_self_star x)
  rwa [mul_vecMulVec, rtr, trace_vecMulVec, dotProduct_comm] at h1

omit [Fintype ι] in
/-- A real linear functional on the Hermitian matrices has the form `Z ↦ Re tr (A Z)` with a Hermitian
matrix `A`. -/
lemma exists_hermitian_rtr (f : Matrix d d 𝕜 →ₗ[ℝ] ℝ) :
    ∃ A : Matrix d d 𝕜, A.IsHermitian ∧ ∀ Z : Matrix d d 𝕜, Z.IsHermitian → f Z = rtr (A * Z) := by
  let G : Matrix d d 𝕜 := fun a b =>
    (f (single b a 1) : 𝕜) - (f (single b a RCLike.I) : 𝕜) * RCLike.I
  have hG (Z : Matrix d d 𝕜) : f Z = rtr (G * Z) := by
    have h1 (a b : d) : f (single b a (Z b a)) = RCLike.re (G a b * Z b a) := by
      have h2 : single b a (Z b a) =
          RCLike.re (Z b a) • single b a (1 : 𝕜) + RCLike.im (Z b a) • single b a RCLike.I := by
        rw [smul_single, smul_single, ← single_add, RCLike.real_smul_eq_coe_mul,
          RCLike.real_smul_eq_coe_mul, mul_one, RCLike.re_add_im]
      have h3 := RCLike.I_im (K := 𝕜) (Z b a)
      have h4 : RCLike.re (G a b * Z b a) = f (single b a 1) * RCLike.re (Z b a) +
          f (single b a RCLike.I) * (RCLike.im (Z b a) * RCLike.im (RCLike.I : 𝕜)) := by
        simp only [G, RCLike.mul_re, map_sub, RCLike.ofReal_re, RCLike.ofReal_im, RCLike.I_re,
          RCLike.mul_im]
        ring
      rw [h2, h4, h3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    conv_lhs => rw [matrix_eq_sum_single Z]
    simp only [map_sum, h1, rtr, Matrix.trace, diag_apply, Matrix.mul_apply]
    exact sum_comm
  refine ⟨(1 / 2 : ℝ) • (G + Gᴴ), ?_, fun Z hZ => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      star_trivial, add_comm]
  · have h : rtr (Gᴴ * Z) = rtr (G * Z) := by
      rw [← rtr_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hZ.eq, rtr_mul_comm]
    rw [smul_mul_assoc, rtr_smul, add_mul, rtr_add, h, hG]
    ring

/-- The families that lie below a measurement. -/
def belowMeasurement (ι d 𝕜 : Type*) [Fintype ι] [DecidableEq d] [RCLike 𝕜] :
    Set (ι → Matrix d d 𝕜) :=
  {Z | ∃ M : ι → Matrix d d 𝕜, IsMeasurement M ∧ ∀ i, (M i - Z i).PosSemidef}

omit [Fintype d] in
lemma convex_belowMeasurement : Convex ℝ (belowMeasurement ι d 𝕜) := by
  rintro Z ⟨M, hM, hZ⟩ W ⟨L, hL, hW⟩ a b ha hb hab
  refine ⟨a • M + b • L, ⟨fun i => ((hM.1 i).smul ha).add ((hL.1 i).smul hb), ?_⟩, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← smul_sum, hM.2, hL.2, ← add_smul,
      hab, one_smul]
  · have h := ((hZ i).smul ha).add ((hW i).smul hb)
    have e : (a • M + b • L) i - (a • Z + b • W) i = a • (M i - Z i) + b • (L i - W i) := by
      simp only [Pi.add_apply, Pi.smul_apply]; module
    rwa [e]

lemma isClosed_belowMeasurement : IsClosed (belowMeasurement ι d 𝕜) := by
  have h1 : IsClosed {Z : ι → Matrix d d 𝕜 | ∀ i, (-Z i).PosSemidef} := by
    have : {Z : ι → Matrix d d 𝕜 | ∀ i, (-Z i).PosSemidef} =
        ⋂ i, (fun Z : ι → Matrix d d 𝕜 => -Z i) ⁻¹' {M | M.PosSemidef} := by ext; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_setOfPred_posSemidef.preimage (continuous_apply i).neg
  have h2 : belowMeasurement ι d 𝕜 = {E : ι → Matrix d d 𝕜 | IsMeasurement E} +
      {Z : ι → Matrix d d 𝕜 | ∀ i, (-Z i).PosSemidef} := by
    ext Z
    refine ⟨fun ⟨M, hM, hZ⟩ => ⟨M, hM, Z - M, fun i => ?_, add_sub_cancel _ _⟩, ?_⟩
    · simpa using hZ i
    · rintro ⟨M, hM, W, hW, rfl⟩
      exact ⟨M, hM, fun i => by simpa using hW i⟩
  rw [h2]
  exact h1.add_left_of_isCompact isCompact_measurements

/-- **Measurements with given lower bounds.** Let `B i` be Hermitian matrices. There is a measurement
`M` with `M i ≥ B i` for all `i` if for all weighted states `A i` the number `∑ tr (A i B i)` is at most
the best probability to find the state. -/
theorem exists_measurement_ge [Nonempty ι] {B : ι → Matrix d d 𝕜} (hB : ∀ i, (B i).IsHermitian)
    (h : ∀ A : ι → Matrix d d 𝕜, (∀ i, (A i).PosSemidef) →
      ∑ i, rtr (A i * B i) ≤ ∑ i, rtr (A i) - optError A) :
    ∃ M : ι → Matrix d d 𝕜, IsMeasurement M ∧ ∀ i, (M i - B i).PosSemidef := by
  classical
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  by_contra hcon
  have : LocallyConvexSpace ℝ (Matrix d d 𝕜) := inferInstanceAs (LocallyConvexSpace ℝ (d → d → 𝕜))
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
    (convex_belowMeasurement (ι := ι) (d := d) (𝕜 := 𝕜)) isClosed_belowMeasurement hcon
  choose A hAh hA using fun i => exists_hermitian_rtr
    ((f : (ι → Matrix d d 𝕜) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.single ℝ (fun _ => Matrix d d 𝕜) i)
  have hfA (Z : ι → Matrix d d 𝕜) (hZ : ∀ i, (Z i).IsHermitian) : f Z = ∑ i, rtr (A i * Z i) := by
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ => Matrix d d 𝕜) Z]
    rw [map_sum]
    exact sum_congr rfl fun i _ => hA i (Z i) (hZ i)
  have hA0 (i : ι) : (A i).PosSemidef := by
    refine posSemidef_of_rtr_mul_nonneg (hAh i) fun P hP => ?_
    obtain ⟨E, hE⟩ : ∃ E : ι → Matrix d d 𝕜, IsMeasurement E := ⟨_, isMeasurement_single i⟩
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨n, hn⟩ := exists_nat_gt ((u - f E) / -rtr (A i * P))
    rw [div_lt_iff₀ (by linarith)] at hn
    have h1 := hf (E - Pi.single i ((n : ℝ) • P)) ⟨E, hE, fun j => by
      rw [Pi.sub_apply, sub_sub_cancel]
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same]; exact hP.smul n.cast_nonneg
      · rw [Pi.single_eq_of_ne hj]; exact PosSemidef.zero⟩
    have h2 : f (Pi.single i ((n : ℝ) • P)) = n * rtr (A i * P) := by
      rw [← rtr_smul, ← mul_smul_comm]
      exact hA i _ (hP.smul n.cast_nonneg).isHermitian
    rw [map_sub, h2] at h1
    linarith
  obtain ⟨E, hE, hopt⟩ := exists_optimal hA0
  have h1 := hf E ⟨E, hE, fun i => by simpa using PosSemidef.zero⟩
  have h2 := h A hA0
  rw [hfA E fun i => (hE.1 i).isHermitian] at h1
  rw [hfA B hB] at hu
  simp only [← hopt, measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib] at h2
  linarith

/-- Tests `F i j` for the pairs `i ≠ j` with `0 ≤ F i j` and `F i j + F j i = 1`. The matrix `F i j` is
the effect of the outcome "`j` and not `i`". The diagonal `F i i` plays no role. -/
def IsTournament (F : ι → ι → Matrix d d 𝕜) : Prop :=
  ∀ i j, i ≠ j → (F i j).PosSemidef ∧ F i j + F j i = 1

/-- The sum over all ordered pairs `i ≠ j` is the sum over the pairs `i < j` of both orders. -/
lemma sum_erase_eq_sum_pairs [LinearOrder ι] (g : ι → ι → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, g i j = ∑ p ∈ pairs ι, (g p.1 p.2 + g p.2 p.1) := by
  rw [sum_pairs_symm, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_erase_eq_sub (mem_univ i)

/-- The sum of the pair errors is at most the total error of any given tests for the pairs. -/
lemma pairSum_le_tournament [LinearOrder ι] {F : ι → ι → Matrix d d 𝕜} (hF : IsTournament F)
    {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) :
    pairSum A ≤ ∑ i, rtr (A i * ∑ j ∈ univ.erase i, F i j) := by
  simp only [mul_sum, rtr_sum]
  rw [sum_erase_eq_sum_pairs fun i j => rtr (A i * F i j)]
  refine sum_le_sum fun p hp => ?_
  have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2.ne
  have h1 := hF p.1 p.2 hne
  have h2 : 1 - F p.2 p.1 = F p.1 p.2 := sub_eq_of_eq_add h1.2.symm
  have hT : IsTest (F p.2 p.1) := ⟨(hF p.2 p.1 hne.symm).1, h2 ▸ h1.1⟩
  refine (pairError_le (hA p.1) (hA p.2) hT).trans (le_of_eq ?_)
  rw [testError, sub_sub_cancel, h2]

/-- For all weighted states there are tests for the pairs whose total error is the sum of the pair
errors. -/
lemma exists_tournament_eq [LinearOrder ι] {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) :
    ∃ F : ι → ι → Matrix d d 𝕜, IsTournament F ∧
      ∑ i, rtr (A i * ∑ j ∈ univ.erase i, F i j) = pairSum A := by
  choose P hP hPe using fun i j => (pairError_eq (hA i) (hA j)).2
  refine ⟨fun i j => if i < j then 1 - P i j else P j i, fun i j hij => ?_, ?_⟩
  · rcases hij.lt_or_gt with h | h
    · simpa [h, h.not_gt] using (hP i j).2
    · simpa [h, h.not_gt] using (hP j i).1
  · simp only [mul_sum, rtr_sum]
    rw [sum_erase_eq_sum_pairs fun i j => rtr (A i * if i < j then 1 - P i j else P j i)]
    refine sum_congr rfl fun p hp => ?_
    have h : p.1 < p.2 := (mem_filter.mp hp).2
    rw [ite_eq_left h, ite_eq_right h.not_gt, ← hPe, testError, sub_sub_cancel]

/-- A constant for the least error is a constant for the measurements from tests for the pairs. -/
theorem exists_measurement_of_const [LinearOrder ι] [Nonempty ι] {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ A : ι → Matrix d d 𝕜, (∀ i, (A i).PosSemidef) → optError A ≤ C * pairSum A)
    {F : ι → ι → Matrix d d 𝕜} (hF : IsTournament F) :
    ∃ M : ι → Matrix d d 𝕜, IsMeasurement M ∧
      ∀ i, (M i - (1 - C • ∑ j ∈ univ.erase i, F i j)).PosSemidef := by
  refine exists_measurement_ge (fun i => ?_) fun A hA => ?_
  · have h : (∑ j ∈ univ.erase i, F i j).PosSemidef :=
      posSemidef_sum _ fun j hj => (hF i j (ne_of_mem_erase hj).symm).1
    exact isHermitian_one.sub (h.smul hC0).isHermitian
  · have h1 := mul_le_mul_of_nonneg_left (pairSum_le_tournament hF hA) hC0
    have h2 := hC A hA
    simp only [Matrix.mul_sub, Matrix.mul_one, rtr_sub, mul_smul_comm, rtr_smul, sum_sub_distrib,
      ← mul_sum (s := (univ : Finset ι)) (a := C)]
    linarith

/-- The other direction, for one family of weighted states. -/
lemma optError_le_of_measurements [LinearOrder ι] {C : ℝ}
    (hC : ∀ F : ι → ι → Matrix d d 𝕜, IsTournament F → ∃ M : ι → Matrix d d 𝕜, IsMeasurement M ∧
      ∀ i, (M i - (1 - C • ∑ j ∈ univ.erase i, F i j)).PosSemidef)
    {A : ι → Matrix d d 𝕜} (hA : ∀ i, (A i).PosSemidef) : optError A ≤ C * pairSum A := by
  obtain ⟨F, hF, hFe⟩ := exists_tournament_eq hA
  obtain ⟨M, hM, hMF⟩ := hC F hF
  refine (optError_le hA hM).trans ?_
  rw [← hFe, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := rtr_mul_nonneg (hA i) (hMF i)
  rw [← rtr_smul, ← mul_smul_comm, ← sub_nonneg, ← rtr_sub, ← Matrix.mul_sub]
  convert h using 3
  abel

end general

/-- **One measurement from tests for all pairs.** Let `N ≥ 2`, and for all `i ≠ j` let `F i j` be
positive semidefinite matrices with `F i j + F j i = 1`, for example projections. Then there is a
measurement `M` with `M i ≥ 1 - (1 + √(1 - 2 / N))² * ∑ j ≠ i, F i j` for all `i`. -/
theorem exists_measurement_of_tournament {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜] {N : ℕ}
    (hN : 2 ≤ N) {F : Fin N → Fin N → Matrix d d 𝕜} (hF : IsTournament F) :
    ∃ M : Fin N → Matrix d d 𝕜, IsMeasurement M ∧
      ∀ i, (M i - (1 - simplexConst N • ∑ j ∈ univ.erase i, F i j)).PosSemidef := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact exists_measurement_of_const (by unfold simplexConst; positivity)
    (fun _ hA => by simpa using optError_le_simplexConst_mul (by simpa using hN) hA) hF

/-- `C` is a constant for the measurements from tests for the pairs of `N` outcomes: for complex
matrices of every size `D` and all tests `F i j ≥ 0` with `F i j + F j i = 1` for `i ≠ j` there is a
measurement `M` with `M i ≥ 1 - C * ∑ j ≠ i, F i j` for all `i`. -/
def IsTournamentConst (N : ℕ) (C : ℝ) : Prop :=
  ∀ (D : ℕ) (F : Fin N → Fin N → Matrix (Fin D) (Fin D) ℂ), IsTournament F →
    ∃ M : Fin N → Matrix (Fin D) (Fin D) ℂ, IsMeasurement M ∧
      ∀ i, (M i - (1 - C • ∑ j ∈ univ.erase i, F i j)).PosSemidef

/-- **The best constant for measurements from tests for the pairs.** For `N ≥ 2` outcomes it is the
same constant `(1 + √(1 - 2 / N))²` as for the least errors. -/
theorem isLeast_tournamentConst {N : ℕ} (hN : 2 ≤ N) :
    IsLeast {C : ℝ | IsTournamentConst N C} (simplexConst N) :=
  ⟨fun _ _ hF => exists_measurement_of_tournament hN hF, fun _ hC =>
    (isLeast_simplexConst hN).2 fun D _ hA => optError_le_of_measurements (hC D) hA⟩

end PairErrors
