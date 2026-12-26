/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairAll
import PairRegionFour

/-!
# The sum of the pair errors and the least error for every number of states

For `N ≥ 3` weighted states with total trace one we bound the least error by the sum `p` of the pair
errors, from below by `2 p / N` and from above by the least of three linear functions of `p`. The
lower bound is attained for every possible `p`. The upper bound is attained for every `p` up to the
value of the regular simplex and for every `p` from the value of the complements of its projections.
For `N = 3` these two values are equal. For `N ≥ 4` this file gives only the upper bound for the
range between them.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

section bounds

variable {ι d 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {A : ι → Matrix d d 𝕜}

/-- The sum of the pair errors does not depend on the names of the states. -/
lemma pairSum_comp_orderIso {κ : Type*} [Fintype κ] [LinearOrder κ] (f : κ ≃o ι)
    (A : ι → Matrix d d 𝕜) : pairSum (fun k => A (f k)) = pairSum A := by
  refine sum_equiv (f.toEquiv.prodCongr f.toEquiv) (fun p => ?_) fun p _ => rfl
  simp [pairs]

omit [LinearOrder ι] in
/-- The least error does not depend on the names of the states. -/
lemma optError_le_comp_equiv {κ : Type*} [Fintype κ] [Nonempty κ] (f : κ ≃ ι)
    (hA : ∀ i, (A i).PosSemidef) : optError A ≤ optError fun k => A (f k) := by
  classical
  obtain ⟨E, hE, hopt⟩ := exists_optimal (A := fun k => A (f k)) fun k => hA (f k)
  have hE' : IsMeasurement fun i => E (f.symm i) :=
    ⟨fun i => hE.posSemidef _, (f.symm.sum_comp E).trans hE.sum_eq_one⟩
  refine (optError_le hA hE').trans_eq ?_
  rw [← hopt, measError, measError, ← f.sum_comp]
  simp

/-- **The bound with the constant of the simplex**, for every number of states and every finite
dimension. -/
theorem optError_le_simplexConst_mul (hι : 2 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef) :
    optError A ≤ simplexConst (Fintype.card ι) * pairSum A := by
  have small {n : ℕ} (hn : 2 ≤ n) (h : Fintype.card ι = n)
      (hb : ∀ B : Fin n → Matrix d d 𝕜, (∀ i, (B i).PosSemidef) →
        optError B ≤ simplexConst n * pairSum B) :
      optError A ≤ simplexConst (Fintype.card ι) * pairSum A := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let f : Fin n ≃o ι := Fintype.orderIsoFinOfCardEq ι h
    have h1 := hb (fun k => A (f k)) fun k => hA (f k)
    rw [pairSum_comp_orderIso f] at h1
    rw [h]
    exact (optError_le_comp_equiv f.toEquiv hA).trans h1
  obtain h2 | h3 | h4 | h5 : Fintype.card ι = 2 ∨ Fintype.card ι = 3 ∨ Fintype.card ι = 4 ∨
      5 ≤ Fintype.card ι := by omega
  · exact small le_rfl h2 fun B hB => by simpa [simplexConst_two] using optError_le_pairSum_two hB
  · exact small (by norm_num) h3 fun B hB => by simpa using optError_three hB
  · exact small (by norm_num) h4 fun B hB => by simpa using optError_four hB
  · exact optError_le_mul_pairSum h5 hA

/-- The upper bound for the least error of `N` weighted states with total trace one and sum `p` of
the pair errors. The first bound is the one with the best constant, the second one is the same bound
for the complements, and the third one is the best test of a random pair. -/
noncomputable def regionBound (N p : ℝ) : ℝ :=
  min (simplexConst N * p)
    (min (1 - (1 - √(1 - 2 / N)) / (2 * √(1 - 2 / N)) *
        (simplexConst N - (1 + simplexConst N * p) / (N - 1)))
      (1 - 2 / N + 2 * p / (N * (N - 1))))

/-- The number `r = √(1 - 2 / N)` and the roots that occur below. -/
lemma sqrt_param {N : ℝ} (hN : 3 ≤ N) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ √(1 - 2 / N) = r ∧
    N = 2 / (1 - r ^ 2) ∧ √(N * (N - 2)) = N * r ∧ √(N / (N - 2)) = 1 / r := by
  have hN0 : 0 < N := by linarith
  have hN2 : 0 < N - 2 := by linarith
  have h0 : 0 < 1 - 2 / N := by rw [sub_pos, div_lt_one hN0]; linarith
  have h1 : √(1 - 2 / N) ^ 2 = 1 - 2 / N := Real.sq_sqrt h0.le
  have hr := Real.sqrt_pos.mpr h0
  have h2 : 0 < 2 / N := by positivity
  refine ⟨√(1 - 2 / N), hr, by nlinarith, rfl, ?_, ?_, ?_⟩
  · rw [h1]; field_simp; ring
  · rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have : N * √(1 - 2 / N) * (N * √(1 - 2 / N)) = N ^ 2 * √(1 - 2 / N) ^ 2 := by ring
    rw [this, h1]; field_simp
  · rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    rw [div_mul_div_comm, one_mul, ← pow_two, h1]; field_simp

/-- The scalar step for the bound from the complements, with `s = 1 - E`. -/
lemma compl_step {N C r p s : ℝ} (hr : 0 < r) (hr1 : r < 1) (hNr : N = 2 / (1 - r ^ 2))
    (hC : C = (1 + r) ^ 2) (h : N * s - 1 - s ≤ C * (p + (N - 1) * (N * s - 2) / 2)) :
    (1 - r) / (2 * r) * (C - (1 + C * p) / (N - 1)) ≤ s := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have h2 : 0 < 1 - r := by linarith
  have hn : 0 < N - 1 := by
    have : N - 1 = (1 + r ^ 2) / (1 - r ^ 2) := by rw [hNr]; field_simp; ring
    rw [this]; positivity
  have h3 : C * N / 2 - 1 = 2 * r / (1 - r) := by
    rw [hC, hNr]
    have : (1 - r ^ 2) = (1 - r) * (1 + r) := by ring
    rw [this]; field_simp; ring
  have h4 : C - (1 + C * p) / (N - 1) ≤ 2 * r / (1 - r) * s := by
    rw [← h3, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hn]
    linarith
  calc _ ≤ (1 - r) / (2 * r) * (2 * r / (1 - r) * s) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = s := by field_simp

/-- **The bounds for the least error by the sum of the pair errors**, for three or more weighted
states with total trace one, in every finite dimension. -/
theorem optError_bounds (hι : 3 ≤ Fintype.card ι) (hA : ∀ i, (A i).PosSemidef)
    (h1 : ∑ i, rtr (A i) = 1) :
    2 * pairSum A / Fintype.card ι ≤ optError A ∧
      optError A ≤ regionBound (Fintype.card ι) (pairSum A) := by
  obtain ⟨_, _⟩ := nonempty_of_sum_rtr h1
  have hN : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have b1 := optError_le_simplexConst_mul (by omega) hA
  have b3 := optError_le_random_pair hA
  have b4 := pairSum_le_optError hA
  obtain ⟨B, hB, hB1, hB2, hB3⟩ := exists_compl hA h1
  have b2 := hB3.trans (optError_le_simplexConst_mul (by omega) hB)
  rw [hB2] at b2
  rw [h1, mul_one] at b3
  set N : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨r, hr, hr1, hr2, hNr, -, -⟩ := sqrt_param hN
  have hn : 0 < N - 1 := by linarith
  refine ⟨by rw [div_le_iff₀ (by linarith)]; linarith, le_min b1 (le_min ?_ ?_)⟩
  · have := compl_step (C := simplexConst N) (s := 1 - optError A) (p := pairSum A) hr hr1
      hNr (by rw [simplexConst, hr2]) (by linarith)
    rw [hr2]
    linarith
  · have h2 : 1 - 2 / N + 2 * pairSum A / (N * (N - 1)) =
        ((N - 1) * (N - 2) + 2 * pairSum A) / (N * (N - 1)) := by field_simp
    rw [h2, le_div_iff₀ (by positivity)]
    linarith

end bounds

section numbers

variable {N : ℕ} {w : Fin N → ℝ}

/-- The sum of the pair errors of numbers in increasing order. -/
lemma pairSum_numberStates (hw : ∀ i, 0 ≤ w i) (hm : Monotone w) :
    pairSum (numberStates w) = (∑ i, ∑ j, min (w i) (w j) - ∑ i, w i) / 2 := by
  have h := sum_pairs_symm fun i j => min (w i) (w j)
  simp only [min_self] at h
  rw [← h, sum_div, pairSum]
  refine sum_congr rfl fun p hp => ?_
  have h1 : w p.1 ≤ w p.2 := hm (mem_filter.mp hp).2.le
  rw [pairError_numberStates hw h1, min_eq_left h1, min_eq_right h1, add_self_div_two]

/-- Numbers in increasing order with sum one give a point of the region. -/
lemma mem_errorRegion_of_monotone (hw : ∀ i, 0 ≤ w i) (hm : Monotone w) {k : Fin N}
    (hk : ∀ i, w i ≤ w k) (h1 : ∑ i, w i = 1) :
    ((∑ i, ∑ j, min (w i) (w j) - 1) / 2, 1 - w k) ∈ errorRegion N :=
  ⟨Unit, inferInstance, inferInstance, numberStates w, numberStates_posSemidef hw,
    by simpa [rtr_numberStates] using h1,
    by rw [pairSum_numberStates hw hm, optError_numberStates hw hk, h1]⟩

end numbers

/-- One state of weight one. -/
lemma zero_mem_errorRegion {N : ℕ} (hN : 1 ≤ N) : ((0 : ℝ), (0 : ℝ)) ∈ errorRegion N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := mem_errorRegion_of_monotone (N := n + 1) (w := fun i => if i = Fin.last n then 1 else 0)
    (k := Fin.last n) (fun i => by positivity) (fun i j hij => ?_)
    (fun i => by rw [ite_eq_left rfl]; split_ifs <;> norm_num) (by simp)
  · simpa [Fin.sum_univ_castSucc, Fin.castSucc_ne_last] using h
  · by_cases hi : i = Fin.last n
    · have : j = Fin.last n := le_antisymm (Fin.le_last j) (hi ▸ hij)
      simp [hi, this]
    · simp only [hi, ite_false]; positivity

/-- `N` equal numbers. -/
lemma equal_mem_errorRegion {N : ℕ} (hN : 1 ≤ N) :
    (((N : ℝ) - 1) / 2, 1 - 1 / (N : ℝ)) ∈ errorRegion N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := mem_errorRegion_of_monotone (N := N) (w := fun _ => 1 / (N : ℝ)) (k := ⟨0, by omega⟩)
    (fun i => by positivity) monotone_const (fun _ => le_rfl) (by simp [hN0.ne'])
  simpa [hN0.ne'] using h

/-- `N - 1` equal numbers and one zero. -/
lemma equal_zero_mem_errorRegion {N : ℕ} (hN : 2 ≤ N) :
    (((N : ℝ) - 2) / 2, 1 - 1 / ((N : ℝ) - 1)) ∈ errorRegion N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := mem_errorRegion_of_monotone (N := n + 1)
    (w := fun i => if i = 0 then 0 else 1 / (n : ℝ)) (k := Fin.last n)
    (fun i => by positivity) (fun i j hij => ?_) (fun i => ?_)
    (by simp [Fin.sum_univ_succ, Fin.succ_ne_zero, hn.ne'])
  · have h0 : Fin.last n ≠ 0 := by simp [Fin.ext_iff]; omega
    have h2 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    simp only [Fin.sum_univ_succ, Fin.succ_ne_zero, h0, ite_true, ite_false, min_self] at h
    simp [h2, hn.ne'] at h
    convert h using 2
    · push_cast; ring
    · push_cast; simp
  · by_cases hj : j = 0
    · have : i = 0 := le_antisymm (hj ▸ hij) (Fin.zero_le i)
      simp [hj, this]
    · simp only [hj, ite_false]; split_ifs <;> first | positivity | exact le_rfl
  · have h0 : Fin.last n ≠ 0 := by simp [Fin.ext_iff]; omega
    simp only [h0, ite_false]; split_ifs <;> first | positivity | exact le_rfl

section simplex

variable {n : ℕ}

/-- The vectors of the regular simplex are unit vectors. -/
lemma realVec_simplexVec (hn : 1 ≤ n) (i : Fin (n + 1)) :
    star (realVec ℂ (simplexVec n) i) ⬝ᵥ realVec ℂ (simplexVec n) i = 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∑ k, simplexVec n i k * simplexVec n i k = 1 := by
    have hs : 1 / √(n : ℝ) * (1 / √n) = 1 / n := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hn0.le, one_mul]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [simplexVec, Fin.lastCases_last, neg_mul_neg, hs]
      simp [hn0.ne']
    · simp only [simplexVec, Fin.lastCases_castSucc]
      have ha : √(1 + 1 / (n : ℝ)) * √(1 + 1 / (n : ℝ)) = 1 + 1 / n :=
        Real.mul_self_sqrt (by positivity)
      generalize √(1 + 1 / (n : ℝ)) = a at ha
      generalize 1 / √(n : ℝ) = s at hs
      have : ∀ k, ((if i = k then a else 0) + (s - a) / n) *
          ((if i = k then a else 0) + (s - a) / n) =
          (if i = k then a * a + 2 * a * ((s - a) / n) else 0) + (s - a) / n * ((s - a) / n) :=
        fun k => by split_ifs <;> ring
      simp only [this, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have h2 : n * ((s - a) / n * ((s - a) / n)) = (s - a) * (s - a) / n := by field_simp
      rw [h2]
      linear_combination (1 - 1 / (n : ℝ)) * ha + 1 / (n : ℝ) * hs
  have e : star (realVec ℂ (simplexVec n) i) ⬝ᵥ realVec ℂ (simplexVec n) i =
      ((∑ k, simplexVec n i k * simplexVec n i k : ℝ) : ℂ) := by simp [dotProduct, realVec]
  rw [e, h, Complex.ofReal_one]

/-- The projections of the regular simplex. -/
noncomputable def simplexProj (n : ℕ) (i : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  vecMulVec (realVec ℂ (simplexVec n) i) (star (realVec ℂ (simplexVec n) i))

/-- The complements of these projections, with total trace one. -/
noncomputable def simplexCompl (n : ℕ) (i : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / ((n + 1) * (n - 1)) : ℝ) • (1 - simplexProj n i)

lemma simplexProj_spec (hn : 1 ≤ n) (i : Fin (n + 1)) : (simplexProj n i).PosSemidef ∧
    (1 - simplexProj n i).PosSemidef ∧ rtr (simplexProj n i) = 1 := by
  have hH : (simplexProj n i)ᴴ = simplexProj n i := by simp [simplexProj, conjTranspose_vecMulVec]
  have h2 : simplexProj n i * simplexProj n i = simplexProj n i := by
    simp [simplexProj, vecMulVec_mul_vecMulVec, realVec_simplexVec hn]
  refine ⟨(isTest_of_proj hH h2).1, (isTest_of_proj hH h2).2, ?_⟩
  rw [simplexProj, rtr, trace_vecMulVec, dotProduct_comm, realVec_simplexVec hn, RCLike.one_re]

lemma simplexCompl_posSemidef (hn : 2 ≤ n) (i : Fin (n + 1)) : (simplexCompl n i).PosSemidef := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (simplexProj_spec (by omega) i).2.1.smul
    (one_div_nonneg.mpr (mul_nonneg (by linarith) (by linarith)))

lemma sum_rtr_simplexCompl (hn : 2 ≤ n) : ∑ i, rtr (simplexCompl n i) = 1 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 (i : Fin (n + 1)) := (simplexProj_spec (by omega) i).2.2
  simp only [simplexCompl, rtr_smul, rtr_sub, h2, rtr_one,
    Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul]
  push_cast
  field_simp

/-- The sum of the pair errors of the complements. -/
lemma pairSum_simplexCompl (hn : 2 ≤ n) : pairSum (simplexCompl n) = (n - 2) * n / (2 * (n - 1)) +
    pairSum (frameStates (realVec ℂ (simplexVec n))) / (n - 1) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have h1 : pairSum (simplexCompl n) = 1 / ((n + 1) * (n - 1)) * ((n - 2) *
      ∑ p ∈ pairs (Fin (n + 1)), (1 : ℝ) +
        ∑ p ∈ pairs (Fin (n + 1)), pairError (simplexProj n p.1) (simplexProj n p.2)) := by
    rw [pairSum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨a1, a2, a3⟩ := simplexProj_spec (by omega) p.1
    obtain ⟨b1, b2, b3⟩ := simplexProj_spec (by omega) p.2
    rw [simplexCompl, simplexCompl, pairError_smul (by positivity), pairError_compl a1 b1 a2 b2, a3,
      b3, rtr_one, Fintype.card_fin]
    ring
  have h3 : pairSum (frameStates (realVec ℂ (simplexVec n))) =
      1 / (n + 1) * ∑ p ∈ pairs (Fin (n + 1)),
        pairError (simplexProj n p.1) (simplexProj n p.2) := by
    rw [pairSum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← pairError_smul (by positivity)]
    simp [frameStates, simplexProj]
  rw [h1, h3, sum_pairs_one, Fintype.card_fin]
  push_cast
  field_simp
  ring

/-- The least error of the complements is at least `1 - (N - 1) / (N (N - 2))`, because every
complement is at most `1 / (N (N - 2))`. -/
lemma le_optError_simplexCompl (hn : 2 ≤ n) :
    1 - n / ((n + 1) * (n - 1) : ℝ) ≤ optError (simplexCompl n) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  refine le_optError fun E hE => ?_
  have h1 : ∑ i, rtr (E i) = n := by rw [← rtr_sum, hE.sum_eq_one, rtr_one]; simp
  have h3 : ∀ i, rtr (simplexCompl n i * E i) ≤ 1 / ((n + 1) * (n - 1)) * rtr (E i) := fun i => by
    have := rtr_mul_nonneg (simplexProj_spec (by omega) i).1 (hE.posSemidef i)
    rw [simplexCompl, smul_mul_assoc, rtr_smul, Matrix.sub_mul, Matrix.one_mul, rtr_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 := sum_le_sum fun i (_ : i ∈ univ) => h3 i
  rw [← mul_sum, h1, one_div_mul_eq_div] at h4
  simp only [measError, Matrix.mul_sub, Matrix.mul_one, rtr_sub, sum_sub_distrib,
    sum_rtr_simplexCompl hn]
  linarith

end simplex

section vertices

/-- The numbers of the simplex in terms of `r = √(1 - 2 / N)`. -/
lemma param_eq {N r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hNr : N = 2 / (1 - r ^ 2)) :
    0 < 1 - r ^ 2 ∧ N - 1 = (1 + r ^ 2) / (1 - r ^ 2) ∧ N - 2 = 2 * r ^ 2 / (1 - r ^ 2) := by
  have h : 0 < 1 - r ^ 2 := by nlinarith
  refine ⟨h, ?_, ?_⟩ <;> rw [hNr] <;> field_simp <;> ring

/-- The first bound at the vertex of the regular simplex. -/
lemma first_simplex {N r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hNr : N = 2 / (1 - r ^ 2)) :
    (1 + r) ^ 2 * ((N - 1 - N * r) / 2) = 1 / N := by
  obtain ⟨h, h1, -⟩ := param_eq hr hr1 hNr
  rw [h1, hNr]; field_simp; ring

/-- The second bound at the vertex of the complements. -/
lemma second_compl {N r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hNr : N = 2 / (1 - r ^ 2)) :
    1 - (1 - r) / (2 * r) * ((1 + r) ^ 2 - (1 + (1 + r) ^ 2 * ((N - 1 - 1 / r) / 2)) / (N - 1)) =
      1 - (N - 1) / (N * (N - 2)) := by
  obtain ⟨h, h1, h2⟩ := param_eq hr hr1 hNr
  rw [h1, h2, hNr]; field_simp; ring

/-- The second bound at the vertex of `N - 1` equal numbers. -/
lemma second_numbers {N r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hNr : N = 2 / (1 - r ^ 2)) :
    1 - (1 - r) / (2 * r) * ((1 + r) ^ 2 - (1 + (1 + r) ^ 2 * ((N - 2) / 2)) / (N - 1)) =
      1 - 1 / (N - 1) := by
  obtain ⟨h, h1, h2⟩ := param_eq hr hr1 hNr
  rw [h1, h2]; field_simp; ring

/-- The sum of the pair errors of the regular simplex. -/
lemma pairSum_simplexVec {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : 0 < r) (hr1 : r < 1)
    (hNr : (n : ℝ) + 1 = 2 / (1 - r ^ 2)) (hr2 : √(1 - 2 / ((n : ℝ) + 1)) = r) :
    pairSum (frameStates (realVec ℂ (simplexVec n))) = ((n : ℝ) + 1 - 1 - (n + 1) * r) / 2 := by
  have h := (optError_simplexVec ℂ hn).2
  rw [simplexConst, hr2, ← first_simplex hr hr1 hNr] at h
  exact mul_left_cancel₀ (by positivity) h

/-- The regular simplex with equally likely states. -/
lemma simplex_mem_errorRegion {N : ℕ} (hN : 3 ≤ N) :
    (((N : ℝ) - 1 - √(N * (N - 2))) / 2, 1 / (N : ℝ)) ∈ errorRegion N := by
  obtain ⟨r, hr, hr1, hr2, hNr, h3, -⟩ := sqrt_param (N := N) (by exact_mod_cast hN)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [h3]
  push_cast at *
  exact ⟨Fin n, inferInstance, inferInstance, frameStates (realVec ℂ (simplexVec n)),
    fun _ => (posSemidef_vecMulVec_self_star _).smul (by positivity),
    sum_rtr_frameStates (realVec_simplexVec (by omega)),
    by rw [pairSum_simplexVec (by omega) hr hr1 hNr hr2, (optError_simplexVec ℂ (by omega)).1]⟩

/-- The complements of the projections of the regular simplex. -/
lemma compl_mem_errorRegion {N : ℕ} (hN : 3 ≤ N) :
    (((N : ℝ) - 1 - √(N / (N - 2))) / 2, 1 - ((N : ℝ) - 1) / (N * (N - 2))) ∈ errorRegion N := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨r, hr, hr1, hr2, hNr, -, h3⟩ := sqrt_param hN3
  have hc := second_compl hr hr1 hNr
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  have hp : pairSum (simplexCompl n) = (((n + 1 : ℕ) : ℝ) - 1 - 1 / r) / 2 := by
    obtain ⟨h, h1, h2⟩ := param_eq hr hr1 hNr
    push_cast at hNr hr2 h1 h2
    rw [pairSum_simplexCompl hn, pairSum_simplexVec (by omega) hr hr1 hNr hr2]
    push_cast
    have e1 : (n : ℝ) - 1 = 2 * r ^ 2 / (1 - r ^ 2) := by linarith
    have e2 : (n : ℝ) = (1 + r ^ 2) / (1 - r ^ 2) := by linarith
    have e3 : (n : ℝ) - 2 = (3 * r ^ 2 - 1) / (1 - r ^ 2) := by
      rw [e2]; field_simp; ring
    rw [e1, e3, e2]; field_simp; ring
  have h1 := sum_rtr_simplexCompl hn
  have hA := simplexCompl_posSemidef hn
  have h4 := (optError_bounds (by simpa using hN) hA h1).2.trans
    ((min_le_right _ _).trans (min_le_left _ _))
  rw [Fintype.card_fin, simplexConst, hr2, hp, hc] at h4
  have h5 := le_optError_simplexCompl hn
  rw [h3]
  refine ⟨Fin n, inferInstance, inferInstance, simplexCompl n, hA, h1, ?_⟩
  rw [hp, Prod.mk.injEq]
  refine ⟨rfl, le_antisymm (h5.trans' (le_of_eq ?_)) h4⟩
  push_cast
  ring

end vertices

/-- The first bound occurs for every `p` up to the value of the regular simplex. -/
lemma regionBound_le_of_small {N : ℕ} (hN : 3 ≤ N) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ ((N : ℝ) - 1 - √(N * (N - 2))) / 2) :
    ∃ m, (p, m) ∈ errorRegion N ∧ regionBound N p ≤ m := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have : NeZero N := ⟨by omega⟩
  obtain ⟨r, hr, hr1, hr2, hNr, h3, -⟩ := sqrt_param hN3
  have e := first_simplex hr hr1 hNr
  have v1 := simplex_mem_errorRegion hN
  rw [h3] at v1 h1
  have hx : 0 < ((N : ℝ) - 1 - N * r) / 2 := by
    have h5 : 0 < 1 / (N : ℝ) := by positivity
    rw [← e] at h5
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h5
  rw [← e] at v1
  refine ⟨(1 + r) ^ 2 * p, ?_, by rw [regionBound, simplexConst, hr2]; exact min_le_left _ _⟩
  simpa using mem_of_line (convex_errorRegion N) (s := 0) (t := (1 + r) ^ 2)
    (by simpa using zero_mem_errorRegion (N := N) (by omega)) (by simpa using v1) h0 h1 hx

/-- The second bound occurs between the value of the complements and `(N - 2) / 2`, the third bound
from there to the largest possible `p`. -/
lemma regionBound_le_of_large {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (h0 : ((N : ℝ) - 1 - √(N / (N - 2))) / 2 ≤ p) (h1 : p ≤ ((N : ℝ) - 1) / 2) :
    ∃ m, (p, m) ∈ errorRegion N ∧ regionBound N p ≤ m := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have : NeZero N := ⟨by omega⟩
  have hconv := convex_errorRegion N
  obtain ⟨r, hr, hr1, hr2, hNr, -, h4⟩ := sqrt_param hN3
  have v2 := compl_mem_errorRegion hN
  have v3 := equal_zero_mem_errorRegion (N := N) (by omega)
  have v4 := equal_mem_errorRegion (N := N) (by omega)
  rcases le_total p ((N - 2) / 2) with h | h
  · refine ⟨_, ?_, (min_le_right _ _).trans (min_le_left _ _)⟩
    have hr3 : 1 < 1 / r := by rw [lt_div_iff₀ hr]; linarith
    rw [h4] at v2 h0
    rw [← second_compl hr hr1 hNr] at v2
    rw [← second_numbers hr hr1 hNr] at v3
    rw [simplexConst, hr2]
    have e (q : ℝ) : 1 - (1 - r) / (2 * r) * ((1 + r) ^ 2 - (1 + (1 + r) ^ 2 * q) / (N - 1)) =
        1 - (1 - r) / (2 * r) * ((1 + r) ^ 2 - 1 / (N - 1)) +
          (1 - r) / (2 * r) * (1 + r) ^ 2 / (N - 1) * q := by ring
    rw [e] at v2 v3 ⊢
    exact mem_of_line hconv v2 v3 h0 h (by linarith)
  · refine ⟨_, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
    have hn : 0 < (N : ℝ) - 1 := by linarith
    rw [← div_mul_eq_mul_div]
    refine mem_of_line hconv ?_ ?_ h h1 (by linarith)
    · convert v3 using 2
      field_simp; ring
    · convert v4 using 2
      field_simp; ring

/-- **The largest error for a given sum `p` of the pair errors.** For `N ≥ 3` weighted states with
total trace one the upper bound is attained for every `p` up to the value of the regular simplex,
and for every `p` from the value of the complements of its projections. -/
theorem isGreatest_errorRegion {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : 0 ≤ p ∧ p ≤ ((N : ℝ) - 1 - √(N * (N - 2))) / 2 ∨
      ((N : ℝ) - 1 - √(N / (N - 2))) / 2 ≤ p ∧ p ≤ ((N : ℝ) - 1) / 2) :
    IsGreatest {e | (p, e) ∈ errorRegion N} (regionBound N p) := by
  have hb : ∀ e, (p, e) ∈ errorRegion N → e ≤ regionBound N p := by
    rintro e ⟨D, _, _, A, hA, h1, h⟩
    rw [Prod.mk.injEq] at h
    rw [h.1, h.2]
    simpa using (optError_bounds (by simpa using hN) hA h1).2
  -- a value that occurs and is not smaller than the bound is the bound
  obtain ⟨m, hm, h⟩ : ∃ m, (p, m) ∈ errorRegion N ∧ regionBound N p ≤ m :=
    hp.elim (fun h => regionBound_le_of_small hN h.1 h.2)
      fun h => regionBound_le_of_large hN h.1 h.2
  exact ⟨le_antisymm h (hb m hm) ▸ hm, hb⟩

/-- The possible values of the sum of the pair errors for total trace one. -/
theorem fst_mem_of_mem_errorRegion {N : ℕ} {p e : ℝ} (h : (p, e) ∈ errorRegion N) :
    0 ≤ p ∧ p ≤ ((N : ℝ) - 1) / 2 := by
  obtain ⟨D, _, _, A, hA, h1, h⟩ := h
  rw [Prod.mk.injEq] at h
  rw [h.1]
  exact ⟨pairSum_nonneg hA, by simpa using pairSum_le hA h1⟩

/-- **The least error for a given sum `p` of the pair errors** is `2 p / N`, for every possible `p`
and every number of states. -/
theorem isLeast_errorRegion {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ ((N : ℝ) - 1) / 2) : IsLeast {e | (p, e) ∈ errorRegion N} (2 * p / N) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have : NeZero N := ⟨by omega⟩
  constructor
  · obtain rfl | h2 : N = 1 ∨ 2 ≤ N := by omega
    · have : p = 0 := le_antisymm (by simpa using hp) hp0
      simpa [this] using zero_mem_errorRegion (N := 1) le_rfl
    · have hn : (2 : ℝ) ≤ N := by exact_mod_cast h2
      have h := mem_of_line (convex_errorRegion N) (s := 0) (t := 2 / N)
        (by simpa using zero_mem_errorRegion hN) ?_ hp0 hp (by linarith)
      · simpa [div_mul_eq_mul_div] using h
      · convert equal_mem_errorRegion hN using 2
        field_simp; ring
  · rintro e ⟨D, _, _, A, hA, h1, h⟩
    rw [Prod.mk.injEq] at h
    have := pairSum_le_optError hA
    rw [Fintype.card_fin] at this
    rw [h.1, h.2, div_le_iff₀ hN0]
    linarith

end PairErrors
