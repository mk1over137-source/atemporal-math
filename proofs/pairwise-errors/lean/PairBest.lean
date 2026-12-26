/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairFrame
import PairThree
import PairFour

/-!
# The constants for three and four states cannot be improved
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- If the bound is an equality at the error `1 / N`, the ratio is the constant of the simplex. -/
lemma scalar_simplex_eq {N p : ℝ} (hN : 2 ≤ N) (hp0 : 0 ≤ p) (hpn : p ≤ (N - 1) / 2)
    (h : 1 / N = tradeoff (N - 1) p) : simplexConst N * p = 1 / N := by
  refine le_antisymm ?_ (scalar_simplex hN hp0 hpn le_rfl h.le)
  have hN0 : 0 < N := by linarith
  have hr0 : 0 ≤ 1 - 2 / N := by rw [sub_nonneg, div_le_one hN0]; exact hN
  rw [simplexConst]
  set r := √(1 - 2 / N) with hr
  have hr1 : r ^ 2 = 1 - 2 / N := Real.sq_sqrt hr0
  have hrn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : 0 < 1 - r ^ 2 := by rw [hr1]; ring_nf; positivity
  have hNr : N = 2 / (1 - r ^ 2) := by rw [hr1]; field_simp; ring
  have hr3 : 0 < 1 - r := by nlinarith
  have hn : 0 < N - 1 := by linarith
  have hnr : N - 1 = (1 + r ^ 2) / (1 - r ^ 2) := by rw [hNr]; field_simp; ring
  have hpn1 : p / (N - 1) ≤ 1 := by rw [div_le_one hn]; linarith
  have hu : 0 ≤ 4 * p * (1 - p / (N - 1)) := mul_nonneg (by linarith) (by linarith)
  have hodds : 4 * p * (1 - p / (N - 1)) = 1 / (N - 1) := by
    rw [tradeoff, div_eq_div_iff hN0.ne' (by linarith)] at h
    rw [eq_div_iff hn.ne']; linarith
  set q := (1 - r) / (2 * (1 + r)) with hq
  have hq0 : 0 < q := by positivity
  have hq2 : 4 * q * (1 - q / (N - 1)) = 1 / (N - 1) := by
    rw [hq, hnr]; field_simp; ring
  have hCq : (1 + r) ^ 2 * q = 1 / N := by
    rw [hq, hNr]; field_simp; ring
  rw [← hCq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_contra hc
  rw [not_le] at hc
  have hqn : q < (N - 1) / 2 := by linarith
  have : 4 * p * (1 - p / (N - 1)) - 4 * q * (1 - q / (N - 1)) =
      4 * (p - q) * (N - 1 - p - q) / (N - 1) := by field_simp; ring
  have : 0 < 4 * (p - q) * (N - 1 - p - q) / (N - 1) :=
    div_pos (mul_pos (by linarith) (by linarith)) hn
  linarith

/-- For the regular simplex, `N` unit vectors in dimension `N - 1` with equal angles, the least error
is `1 / N` and equals `(1 + √(1 - 2 / N))²` times the sum of the pair errors. -/
theorem optError_simplex (hι : 2 ≤ Fintype.card ι) (hd : Fintype.card ι = Fintype.card d + 1)
    (v : ι → d → 𝕜) (c : ℝ) (hunit : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hangle : ∀ i j, i ≠ j → ‖star (v i) ⬝ᵥ v j‖ ^ 2 = c)
    (htight : ∑ i, vecMulVec (v i) (star (v i)) =
      ((Fintype.card ι : ℝ) / Fintype.card d) • (1 : Matrix d d 𝕜)) :
    optError (frameStates v) = 1 / Fintype.card ι ∧
      simplexConst (Fintype.card ι) * pairSum (frameStates v) = 1 / Fintype.card ι := by
  obtain ⟨h1, h2⟩ := optError_frameStates hι v c hunit hangle htight
  have hN : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have hd' : (Fintype.card ι : ℝ) = Fintype.card d + 1 := by exact_mod_cast hd
  have h3 : optError (frameStates v) = 1 / Fintype.card ι := by
    have : (Fintype.card d : ℝ) + 1 ≠ 0 := by linarith
    rw [h1, hd']; field_simp; ring
  have hA : ∀ i, (frameStates v i).PosSemidef := fun i =>
    (posSemidef_vecMulVec_self_star (v i)).smul (by positivity)
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hA1 := sum_rtr_frameStates hunit
  exact ⟨h3, scalar_simplex_eq hN (pairSum_nonneg hA) (pairSum_le hA hA1) (h3 ▸ h2)⟩

/-- A family of real vectors, seen in `𝕜`. -/
def realVec (𝕜 : Type*) [RCLike 𝕜] (w : ι → d → ℝ) (i : ι) (k : d) : 𝕜 := (w i k : 𝕜)

/-- The regular simplex given by real vectors. -/
theorem optError_simplex_real (𝕜 : Type*) [RCLike 𝕜] (hι : 2 ≤ Fintype.card ι)
    (hd : Fintype.card ι = Fintype.card d + 1) (w : ι → d → ℝ) (c : ℝ)
    (hunit : ∀ i, ∑ k, w i k * w i k = 1) (hangle : ∀ i j, i ≠ j → ∑ k, w i k * w j k = c)
    (htight : ∀ k l, ∑ i, w i k * w i l =
      if k = l then (Fintype.card ι : ℝ) / Fintype.card d else 0) :
    optError (frameStates (realVec 𝕜 w)) = 1 / Fintype.card ι ∧
      simplexConst (Fintype.card ι) * pairSum (frameStates (realVec 𝕜 w)) =
        1 / Fintype.card ι := by
  have e (i j : ι) : star (realVec 𝕜 w i) ⬝ᵥ realVec 𝕜 w j = ((∑ k, w i k * w j k : ℝ) : 𝕜) := by
    simp [dotProduct, realVec]
  refine optError_simplex hι hd _ (c ^ 2) (fun i => ?_) (fun i j hij => ?_) ?_
  · rw [e, hunit]; simp
  · rw [e, hangle i j hij, RCLike.norm_ofReal, sq_abs]
  · ext k l
    have h1 : (∑ i, vecMulVec (realVec 𝕜 w i) (star (realVec 𝕜 w i))) k l =
        ((∑ i, w i k * w i l : ℝ) : 𝕜) := by
      simp [Matrix.sum_apply, vecMulVec, realVec]
    rw [h1, htight, Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul]
    split_ifs <;> simp

/-- The regular simplex: `n + 1` unit vectors in dimension `n` with equal angles. -/
noncomputable def simplexVec (n : ℕ) : Fin (n + 1) → Fin n → ℝ :=
  Fin.lastCases (fun _ => -(1 / √n))
    fun i k => (if i = k then √(1 + 1 / n) else 0) + (1 / √n - √(1 + 1 / n)) / n

/-- **The constant of the simplex is attained for every number of states.** For `n + 1` equally likely
states at the vertices of the regular simplex in dimension `n` the least error is `1 / (n + 1)`, and
this is the constant `(1 + √(1 - 2 / (n + 1)))²` times the sum of the pair errors. -/
theorem optError_simplexVec (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    optError (frameStates (realVec 𝕜 (simplexVec n))) = 1 / ((n : ℝ) + 1) ∧
      simplexConst ((n : ℝ) + 1) * pairSum (frameStates (realVec 𝕜 (simplexVec n))) =
        1 / ((n : ℝ) + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set a := √(1 + 1 / (n : ℝ)) with ha
  set s := 1 / √(n : ℝ) with hs
  set b := (s - a) / n with hb
  have ha2 : a * a = 1 + 1 / n := Real.mul_self_sqrt (by positivity)
  have hs2 : n * (s * s) = 1 := by
    have : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
    rw [hs, div_mul_div_comm, this]; field_simp
  have hab : n * b = s - a := by rw [hb]; field_simp
  have hq : 2 * (a * b) + n * (b * b) = -(1 / n) := by
    have h1 : n * (2 * (a * b) + n * (b * b)) = n * -(1 / (n : ℝ)) := by
      have h2 : n * (2 * (a * b) + n * (b * b)) = (a + n * b) * (a + n * b) - a * a := by ring
      have h3 : s * s = 1 / n := by field_simp; linarith
      rw [h2, hab, add_sub_cancel, ha2, h3]; field_simp; ring
    exact mul_left_cancel₀ hn0.ne' h1
  have hl (k : Fin n) : simplexVec n (Fin.last n) k = -s := by simp [simplexVec, hs]
  have hc (i k : Fin n) : simplexVec n i.castSucc k = (if i = k then a else 0) + b := by
    simp [simplexVec, ha, hb, hs]
  have hc' (i k : Fin n) : simplexVec n i.castSucc k = (if k = i then a else 0) + b := by
    rw [hc]; simp only [eq_comm]
  have hsum (i : Fin n) : ∑ k, ((if i = k then a else 0) + b) = s := by
    simp [sum_add_distrib, hab]
  have hprod (i j : Fin n) : ∑ k, ((if i = k then a else 0) + b) * ((if j = k then a else 0) + b) =
      (if i = j then a * a else 0) - 1 / n := by
    have : ∀ k, ((if i = k then a else 0) + b) * ((if j = k then a else 0) + b) =
        (if i = k then (if j = k then a * a else 0) else 0) + (if i = k then a * b else 0) +
          (if j = k then a * b else 0) + b * b := fun k => by split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, @eq_comm _ j i]
    linarith
  have h := optError_simplex_real 𝕜 (by simpa using hn) (by simp) (simplexVec n) (-(1 / n)) ?_ ?_ ?_
  · simpa using h
  · refine Fin.lastCases ?_ fun i => ?_
    · simp [hl, hs2]
    · simp only [hc, hprod, ite_true, ha2]; ring
  · refine Fin.lastCases (Fin.lastCases (fun h => (h rfl).elim) fun j _ => ?_) fun i =>
      Fin.lastCases (fun _ => ?_) fun j hij => ?_
    · simp only [hl, hc, ← mul_sum, hsum]; field_simp; linarith
    · simp only [hl, hc, ← sum_mul, hsum]; field_simp; linarith
    · have : i ≠ j := fun h => hij (by rw [h])
      simp only [hc, hprod, ite_eq_right this]; ring
  · intro k l
    rw [Fin.sum_univ_castSucc]
    simp only [hl, hc', hprod]
    have h3 : s * s = 1 / n := by field_simp; linarith
    simp only [Fintype.card_fin]
    split_ifs
    · rw [neg_mul_neg, h3, ha2]; push_cast; field_simp; ring
    · rw [neg_mul_neg, h3]; ring

/-- Three unit vectors in the plane at angles of 120 degrees. -/
noncomputable def trine : Fin 3 → Fin 2 → ℝ :=
  ![![1, 0], ![-1 / 2, √3 / 2], ![-1 / 2, -(√3 / 2)]]

/-- The four vertices of a regular tetrahedron. -/
noncomputable def tetrahedron : Fin 4 → Fin 3 → ℝ :=
  ![![√3 / 3, √3 / 3, √3 / 3], ![√3 / 3, -(√3 / 3), -(√3 / 3)],
    ![-(√3 / 3), √3 / 3, -(√3 / 3)], ![-(√3 / 3), -(√3 / 3), √3 / 3]]

/-- Three equally likely states at angles of 120 degrees: the constant is attained. -/
theorem optError_trine (𝕜 : Type*) [RCLike 𝕜] :
    optError (frameStates (realVec 𝕜 trine)) = 1 / 3 ∧
      simplexConst 3 * pairSum (frameStates (realVec 𝕜 trine)) = 1 / 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := optError_simplex_real 𝕜 (by simp) (by simp) trine (-1 / 2) ?_ ?_ ?_
  · simpa using h
  · intro i
    fin_cases i <;> simp [trine, Fin.sum_univ_two] <;> nlinarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [trine, Fin.sum_univ_two] at hij ⊢ <;> nlinarith
  · intro k l
    fin_cases k <;> fin_cases l <;> simp [trine, Fin.sum_univ_three] <;> nlinarith

/-- Four equally likely states at the vertices of a tetrahedron: the constant is attained. -/
theorem optError_tetrahedron (𝕜 : Type*) [RCLike 𝕜] :
    optError (frameStates (realVec 𝕜 tetrahedron)) = 1 / 4 ∧
      simplexConst 4 * pairSum (frameStates (realVec 𝕜 tetrahedron)) = 1 / 4 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := optError_simplex_real 𝕜 (by simp) (by simp) tetrahedron (-1 / 3) ?_ ?_ ?_
  · simpa using h
  · intro i
    fin_cases i <;> simp [tetrahedron, Fin.sum_univ_three] <;> nlinarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [tetrahedron, Fin.sum_univ_three] at hij ⊢ <;> nlinarith
  · intro k l
    fin_cases k <;> fin_cases l <;> simp [tetrahedron, Fin.sum_univ_four] <;> nlinarith

/-- `C` bounds the least error for `N` weighted states by the sum of the pair errors, in every finite
dimension. -/
def IsPairConst (N : ℕ) (C : ℝ) : Prop :=
  ∀ (D : ℕ) (A : Fin N → Matrix (Fin D) (Fin D) ℂ), (∀ i, (A i).PosSemidef) →
    optError A ≤ C * pairSum A

lemma le_of_attained {N D : ℕ} {C C₀ e : ℝ} {A : Fin N → Matrix (Fin D) (Fin D) ℂ}
    (hA : ∀ i, (A i).PosSemidef) (he : 0 < e) (h1 : optError A = e) (h2 : C₀ * pairSum A = e)
    (hC : IsPairConst N C) : C₀ ≤ C := by
  have h := hC D A hA
  have hp : 0 < pairSum A := (pairSum_nonneg hA).lt_of_ne fun h0 => by
    rw [← h0, mul_zero] at h2; linarith
  rw [h1, ← h2] at h
  exact le_of_mul_le_mul_right h hp

/-- **The best constant for three states** is `(1 + √(1/3))² = (4 + 2√3)/3`. -/
theorem isLeast_three : IsLeast {C | IsPairConst 3 C} (simplexConst 3) :=
  ⟨fun _ _ hA => optError_three hA, fun _ hC => le_of_attained
    (fun _ => (posSemidef_vecMulVec_self_star _).smul (by positivity)) (by norm_num)
    (optError_trine ℂ).1 (optError_trine ℂ).2 hC⟩

/-- **The best constant for four states** is `(1 + √(1/2))² = (3 + 2√2)/2`. -/
theorem isLeast_four : IsLeast {C | IsPairConst 4 C} (simplexConst 4) :=
  ⟨fun _ _ hA => optError_four hA, fun _ hC => le_of_attained
    (fun _ => (posSemidef_vecMulVec_self_star _).smul (by positivity)) (by norm_num)
    (optError_tetrahedron ℂ).1 (optError_tetrahedron ℂ).2 hC⟩

end PairErrors
