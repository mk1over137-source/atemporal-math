import Mathlib

/-!
# A sharp discriminant inequality (the pointwise dual form)

For real points `x k` and points `z j` in the upper half plane,
`∏_{i<k} |x k - x i|² ∏_{j,l} |z j - conj (z l)| ≤ ∏_{k,j} |x k - z j|² ∏_k ∑_j 2 Im z j / |x k - z j|²`,
and the corresponding inequality on the circle.  The proof is Hadamard's determinant inequality for
the Takenaka-Malmquist basis.
-/

open Finset Polynomial Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace LogGas

variable {N : ℕ}

/-! ### Hadamard's inequality -/

/-- **Hadamard's determinant inequality** for complex matrices. -/
theorem norm_det_sq_le (M : Matrix (Fin N) (Fin N) ℂ) :
    ‖M.det‖ ^ 2 ≤ ∏ k, ∑ j, ‖M k j‖ ^ 2 := by
  by_cases h0 : ∃ k, ∑ j, ‖M k j‖ ^ 2 = 0
  · obtain ⟨k, hk⟩ := h0
    have hrow : ∀ j, M k j = 0 := fun j => by
      have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖M k j‖).1 hk j (mem_univ j)
      simpa using this
    rw [det_eq_zero_of_row_eq_zero k hrow, norm_zero, zero_pow two_ne_zero]
    exact prod_nonneg fun k _ => sum_nonneg fun j _ => sq_nonneg _
  push Not at h0
  have hpos : ∀ k, 0 < ∑ j, ‖M k j‖ ^ 2 := fun k =>
    lt_of_le_of_ne (sum_nonneg fun j _ => sq_nonneg _) (h0 k).symm
  -- normalise the rows
  set c : Fin N → ℝ := fun k => (Real.sqrt (∑ j, ‖M k j‖ ^ 2))⁻¹ with hc
  have hc2 : ∀ k, c k ^ 2 * ∑ j, ‖M k j‖ ^ 2 = 1 := fun k => by
    rw [hc, inv_pow, Real.sq_sqrt (hpos k).le, inv_mul_cancel₀ (hpos k).ne']
  set A : Matrix (Fin N) (Fin N) ℂ := of fun k j => (c k : ℂ) * M k j with hA
  have hdetA : A.det = (∏ k, (c k : ℂ)) * M.det := det_mul_column _ _
  set G : Matrix (Fin N) (Fin N) ℂ := A * Aᴴ with hG
  have hGp : G.PosSemidef := posSemidef_self_mul_conjTranspose A
  have hdiag : ∀ k, G k k = 1 := fun k => by
    have e1 : G k k = ((∑ j, ‖A k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hG, Matrix.mul_apply]
      push_cast
      refine sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have e2 : ∑ j, ‖A k j‖ ^ 2 = 1 := by
      rw [← hc2 k, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hA, of_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e1, e2, Complex.ofReal_one]
  have htr : ∑ i, hGp.1.eigenvalues i = N := by
    have h1 := hGp.1.trace_eq_sum_eigenvalues
    rw [trace] at h1
    simp only [diag_apply, hdiag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h1
    have h2 : ((∑ i, hGp.1.eigenvalues i : ℝ) : ℂ) = ((N : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_natCast, h1]
      rfl
    exact Complex.ofReal_injective h2
  have hprod : ∏ i, hGp.1.eigenvalues i ≤ 1 := by
    calc ∏ i, hGp.1.eigenvalues i ≤ ∏ i, Real.exp (hGp.1.eigenvalues i - 1) :=
          Finset.prod_le_prod₀ (fun i _ => hGp.eigenvalues_nonneg i) fun i _ => by
            linarith [Real.add_one_le_exp (hGp.1.eigenvalues i - 1)]
      _ = 1 := by
          rw [← Real.exp_sum, sum_sub_distrib, htr]
          simp
  have hdetG : ‖A.det‖ ^ 2 = ∏ i, hGp.1.eigenvalues i := by
    have h1 := hGp.1.det_eq_prod_eigenvalues
    have h2 : G.det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [hG, det_mul, det_conjTranspose, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have h3 : ((‖A.det‖ ^ 2 : ℝ) : ℂ) = ((∏ i, hGp.1.eigenvalues i : ℝ) : ℂ) := by
      rw [← h2, h1, Complex.ofReal_prod]
      rfl
    exact Complex.ofReal_injective h3
  rw [← hdetG, hdetA, norm_mul, mul_pow, norm_prod, ← prod_pow] at hprod
  have e3 : ∀ k, ‖(c k : ℂ)‖ ^ 2 = (∑ j, ‖M k j‖ ^ 2)⁻¹ := fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact eq_inv_of_mul_eq_one_left (hc2 k)
  simp only [e3, prod_inv_distrib] at hprod
  rwa [inv_mul_le_iff₀ (prod_pos fun k _ => hpos k), mul_one] at hprod

/-! ### The determinant of the Takenaka-Malmquist numerators -/

/-- `∏_{l<j} (X - a l) ∏_{l>j} (β l - γ l X)`. -/
noncomputable def tmPoly (a β γ : Fin N → ℂ) (j : Fin N) : ℂ[X] :=
  (∏ l ∈ Iio j, (X - C (a l))) * ∏ l ∈ Ioi j, (C (β l) - C (γ l) * X)

theorem natDegree_tmPoly_lt (a β γ : Fin N → ℂ) (j : Fin N) : (tmPoly a β γ j).natDegree < N := by
  have h1 : (∏ l ∈ Iio j, (X - C (a l))).natDegree ≤ #(Iio j) := by
    refine (natDegree_prod_le _ _).trans ?_
    simp
  have h2 : (∏ l ∈ Ioi j, (C (β l) - C (γ l) * X)).natDegree ≤ #(Ioi j) := by
    refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans_eq (by simp))
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h3 := natDegree_mul_le (p := ∏ l ∈ Iio j, (X - C (a l)))
    (q := ∏ l ∈ Ioi j, (C (β l) - C (γ l) * X))
  have h4 : #(Iio j) + #(Ioi j) < N := by
    rw [Fin.card_Iio, Fin.card_Ioi]
    have := j.2
    omega
  exact lt_of_le_of_lt h3 (lt_of_le_of_lt (add_le_add h1 h2) h4)

theorem eval_tmPoly (a β γ : Fin N → ℂ) (j : Fin N) (x : ℂ) : (tmPoly a β γ j).eval x =
    (∏ l ∈ Iio j, (x - a l)) * ∏ l ∈ Ioi j, (β l - γ l * x) := by
  simp [tmPoly, eval_prod]

theorem eval_matrix_eq (p : Fin N → ℂ[X]) (hp : ∀ j, (p j).natDegree < N) (x : Fin N → ℂ) :
    (of fun k j => (p j).eval (x k)) = vandermonde x * of fun m j : Fin N => (p j).coeff m := by
  ext k j
  rw [Matrix.mul_apply, of_apply, eval_eq_sum_range' (hp j), ← Fin.sum_univ_eq_sum_range
    (fun m => (p j).coeff m * x k ^ m)]
  exact sum_congr rfl fun m _ => by rw [vandermonde_apply, of_apply, mul_comm]

/-- For distinct `a`, the determinant is a Vandermonde determinant times `∏_{j<l} (β l - γ l a j)`. -/
theorem det_tmPoly {a : Fin N → ℂ} (ha : Function.Injective a) (β γ x : Fin N → ℂ) :
    (of fun k j => (tmPoly a β γ j).eval (x k)).det =
      (vandermonde x).det * ∏ j, ∏ l ∈ Ioi j, (β l - γ l * a j) := by
  have hdeg := natDegree_tmPoly_lt a β γ
  set c := (of fun m j : Fin N => (tmPoly a β γ j).coeff m).det with hc
  have h1 : ∀ x : Fin N → ℂ, (of fun k j => (tmPoly a β γ j).eval (x k)).det =
      (vandermonde x).det * c := fun x => by
    rw [eval_matrix_eq _ hdeg, det_mul]
  have h2 : (of fun k j => (tmPoly a β γ j).eval (a k)).det =
      (vandermonde a).det * ∏ j, ∏ l ∈ Ioi j, (β l - γ l * a j) := by
    rw [det_of_isLowerTriangular]
    · simp only [of_apply, eval_tmPoly, prod_mul_distrib]
      congr 1
      rw [det_vandermonde]
      exact prod_comm' (by simp)
    · intro k j hkj
      have hkj' : k < j := hkj
      rw [of_apply, eval_tmPoly, prod_eq_zero (mem_Iio.2 hkj') (sub_self (a k)), zero_mul]
  rw [h1 a] at h2
  rw [h1 x, mul_left_cancel₀ (det_vandermonde_ne_zero_iff.2 ha) h2]

/-- The common form of the two inequalities, for distinct `a`. -/
theorem det_inequality {a : Fin N → ℂ} (ha : Function.Injective a) (β γ x : Fin N → ℂ)
    {c : Fin N → ℝ} (hc : ∀ j, 0 ≤ c j) (hx : ∀ k l, ‖β l - γ l * x k‖ = ‖x k - a l‖) :
    (∏ i, ∏ k ∈ Ioi i, ‖x k - x i‖ ^ 2) *
      ((∏ j, c j) * ∏ j, ∏ l ∈ Ioi j, ‖β l - γ l * a j‖ ^ 2) ≤
      ∏ k, ∑ j, c j * ∏ l ∈ univ.erase j, ‖x k - a l‖ ^ 2 := by
  have key := norm_det_sq_le (of fun k j => (Real.sqrt (c j) : ℂ) * (tmPoly a β γ j).eval (x k))
  have e1 : (of fun k j => (Real.sqrt (c j) : ℂ) * (tmPoly a β γ j).eval (x k)).det =
      (∏ j, (Real.sqrt (c j) : ℂ)) * (of fun k j => (tmPoly a β γ j).eval (x k)).det :=
    det_mul_row _ _
  rw [e1, det_tmPoly ha, det_vandermonde] at key
  have hs : ∀ j, ‖(Real.sqrt (c j) : ℂ)‖ ^ 2 = c j := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hc j)]
  have e2 : ∀ k j, ‖(tmPoly a β γ j).eval (x k)‖ ^ 2 = ∏ l ∈ univ.erase j, ‖x k - a l‖ ^ 2 := by
    intro k j
    rw [eval_tmPoly, norm_mul, norm_prod, norm_prod, prod_congr rfl fun l _ => hx k l, prod_pow]
    congr 1
    rw [← prod_union]
    · refine prod_congr ?_ fun _ _ => rfl
      ext l
      simp [lt_or_lt_iff_ne]
    · exact disjoint_left.2 fun l h1 h2 => absurd (mem_Iio.1 h1) (not_lt.2 (mem_Ioi.1 h2).le)
  simp only [norm_mul, mul_pow, norm_prod, ← prod_pow, of_apply, hs, e2] at key
  refine le_of_eq_of_le ?_ key
  ring

/-- Perturbation to distinct points. -/
theorem eventually_injective (a : Fin N → ℂ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Function.Injective fun j => a j + ε * (j : ℕ) := by
  have h : ∀ i j : Fin N, i ≠ j → ∀ᶠ ε : ℝ in 𝓝[>] 0, a i + ε * (i : ℕ) ≠ a j + ε * (j : ℕ) := by
    intro i j hij
    by_cases hz : a i = a j
    · filter_upwards [self_mem_nhdsWithin] with ε hε h1
      rw [hz, add_right_inj] at h1
      have h2 : (ε : ℂ) ≠ 0 := by exact_mod_cast (Set.mem_Ioi.1 hε).ne'
      exact hij (Fin.ext (by exact_mod_cast mul_left_cancel₀ h2 h1))
    · have h1 : Tendsto (fun ε : ℝ => a i + ε * (i : ℕ) - (a j + ε * (j : ℕ))) (𝓝 0)
          (𝓝 (a i + (0 : ℝ) * (i : ℕ) - (a j + (0 : ℝ) * (j : ℕ)))) :=
        (by fun_prop : Continuous fun ε : ℝ =>
          a i + ε * (i : ℕ) - (a j + ε * (j : ℕ))).tendsto 0
      have h2 : a i + ((0 : ℝ) : ℂ) * (i : ℕ) - (a j + ((0 : ℝ) : ℂ) * (j : ℕ)) ≠ 0 := by
        simpa [sub_eq_zero] using hz
      filter_upwards [(h1.eventually_ne h2).filter_mono nhdsWithin_le_nhds] with ε hε
      exact sub_ne_zero.1 hε
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j : Fin N, i ≠ j →
      a i + ε * (i : ℕ) ≠ a j + ε * (j : ℕ) := by
    simp only [eventually_all]
    exact h
  filter_upwards [h2] with ε hε i j hij
  by_contra hne
  exact hε i j hne hij

/-- The off-diagonal products over ordered pairs, for a symmetric function. -/
theorem prod_prod_eq {f : Fin N → Fin N → ℝ} (hf : ∀ j l, f j l = f l j) :
    ∏ j, ∏ l, f j l = (∏ j, f j j) * ∏ j, ∏ l ∈ Ioi j, f j l ^ 2 := by
  have h1 : ∀ j, ∏ l, f j l = f j j * ((∏ l ∈ Iio j, f j l) * ∏ l ∈ Ioi j, f j l) := fun j => by
    rw [← mul_prod_erase univ _ (mem_univ j), ← prod_union]
    · congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext l
      simp [lt_or_lt_iff_ne]
    · exact disjoint_left.2 fun l h1 h2 => absurd (mem_Iio.1 h1) (not_lt.2 (mem_Ioi.1 h2).le)
  have h2 : ∏ j, ∏ l ∈ Iio j, f j l = ∏ j, ∏ l ∈ Ioi j, f j l := by
    rw [prod_comm' (t' := univ) (s' := fun l => Ioi l) (by simp)]
    exact prod_congr rfl fun j _ => prod_congr rfl fun l _ => hf l j
  simp only [h1, prod_mul_distrib, h2, sq]

theorem sum_mul_prod_erase {b c : Fin N → ℝ} (hb : ∀ j, b j ≠ 0) :
    ∑ j, c j * ∏ l ∈ univ.erase j, b l = (∏ l, b l) * ∑ j, c j / b j := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_prod_erase univ b (mem_univ j)]
  field_simp [hb j]

/-- **The discriminant inequality on the line.**  For real `x k` and `z j` in the upper half plane. -/
theorem discriminant_inequality_line (x : Fin N → ℝ) (z : Fin N → ℂ) (hz : ∀ j, 0 < (z j).im) :
    (∏ i, ∏ k ∈ Ioi i, (x k - x i) ^ 2) * ∏ j, ∏ l, ‖z j - conj (z l)‖ ≤
      (∏ k, ∏ j, ‖(x k : ℂ) - z j‖ ^ 2) * ∏ k, ∑ j, 2 * (z j).im / ‖(x k : ℂ) - z j‖ ^ 2 := by
  -- the polynomial form, for all `z` in the upper half plane
  have key : ∀ z : Fin N → ℂ, (∀ j, 0 < (z j).im) → Function.Injective z →
      (∏ i, ∏ k ∈ Ioi i, (x k - x i) ^ 2) * ∏ j, ∏ l, ‖z j - conj (z l)‖ ≤
      ∏ k, ∑ j, 2 * (z j).im * ∏ l ∈ univ.erase j, ‖(x k : ℂ) - z l‖ ^ 2 := by
    intro z hz hinj
    have h1 := det_inequality hinj (fun l => -conj (z l)) (fun _ => -1) (fun k => (x k : ℂ))
      (c := fun j => 2 * (z j).im) (fun j => by linarith [hz j]) (fun k l => by
        rw [← Complex.norm_conj ((x k : ℂ) - z l), map_sub, Complex.conj_ofReal]
        ring_nf)
    refine le_of_eq_of_le ?_ h1
    congr 1
    · refine prod_congr rfl fun i _ => prod_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [prod_prod_eq fun j l => ?_]
      · congr 1
        · refine prod_congr rfl fun j _ => ?_
          have : z j - conj (z j) = ((2 * (z j).im : ℝ) : ℂ) * Complex.I := by
            rw [Complex.sub_conj]
          rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith [hz j])]
        · refine prod_congr rfl fun j _ => prod_congr rfl fun l _ => ?_
          ring_nf
      · rw [← Complex.norm_conj (z j - conj (z l)), map_sub, Complex.conj_conj, norm_sub_rev]
  -- remove the assumption that the `z j` are distinct
  have key2 : (∏ i, ∏ k ∈ Ioi i, (x k - x i) ^ 2) * ∏ j, ∏ l, ‖z j - conj (z l)‖ ≤
      ∏ k, ∑ j, 2 * (z j).im * ∏ l ∈ univ.erase j, ‖(x k : ℂ) - z l‖ ^ 2 := by
    have hc : ∀ G : ℝ → ℝ, Continuous G → Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := fun G hG =>
      (hG.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := hc (fun ε : ℝ => (∏ i, ∏ k ∈ Ioi i, (x k - x i) ^ 2) *
      ∏ j : Fin N, ∏ l : Fin N, ‖z j + ε * (j : ℕ) - conj (z l + ε * (l : ℕ))‖) (by fun_prop)
    have h2 := hc (fun ε : ℝ => ∏ k : Fin N, ∑ j : Fin N, 2 * (z j + ε * (j : ℕ)).im *
      ∏ l ∈ univ.erase j, ‖(x k : ℂ) - (z l + ε * (l : ℕ))‖ ^ 2) (by fun_prop)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1 h2
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [eventually_injective z] with ε hε
    refine key (fun j => z j + ε * (j : ℕ)) (fun j => ?_) hε
    have : (z j + ε * (j : ℕ)).im = (z j).im := by simp
    rw [this]
    exact hz j
  refine key2.trans_eq ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => sum_mul_prod_erase fun j => ?_
  refine pow_ne_zero _ (norm_ne_zero_iff.2 fun h => (hz j).ne ?_)
  have := congrArg Complex.im h
  simp at this
  linarith

/-- **The discriminant inequality on the circle.**  For `|x k| = 1` and `|a j| < 1`; the factor
`∑ j, (1 - |a j|²) / |x k - a j|²` is `|B'(x k)|` for the Blaschke product `B` with zeros `a j`. -/
theorem discriminant_inequality_circle (x a : Fin N → ℂ) (hx : ∀ k, ‖x k‖ = 1)
    (ha : ∀ j, ‖a j‖ < 1) :
    (∏ i, ∏ k ∈ Ioi i, ‖x k - x i‖ ^ 2) * ∏ j, ∏ l, ‖1 - conj (a l) * a j‖ ≤
      (∏ k, ∏ j, ‖x k - a j‖ ^ 2) * ∏ k, ∑ j, (1 - ‖a j‖ ^ 2) / ‖x k - a j‖ ^ 2 := by
  have hxc : ∀ k, x k * conj (x k) = 1 := fun k => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
    norm_num
  have key : ∀ a : Fin N → ℂ, (∀ j, ‖a j‖ < 1) → Function.Injective a →
      (∏ i, ∏ k ∈ Ioi i, ‖x k - x i‖ ^ 2) * ∏ j, ∏ l, ‖1 - conj (a l) * a j‖ ≤
      ∏ k, ∑ j, (1 - ‖a j‖ ^ 2) * ∏ l ∈ univ.erase j, ‖x k - a l‖ ^ 2 := by
    intro a ha hinj
    have h1 := det_inequality hinj (fun _ => 1) (fun l => conj (a l)) x
      (c := fun j => 1 - ‖a j‖ ^ 2) (fun j => by nlinarith [ha j, norm_nonneg (a j)]) (fun k l => by
        have : 1 - conj (a l) * x k = x k * conj (x k - a l) := by
          rw [map_sub, mul_sub, hxc]
          ring
        rw [this, norm_mul, hx, one_mul, Complex.norm_conj])
    refine le_of_eq_of_le ?_ h1
    congr 1
    rw [prod_prod_eq fun j l => ?_]
    · congr 1
      refine prod_congr rfl fun j _ => ?_
      have : 1 - conj (a j) * a j = ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      rw [this, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by nlinarith [ha j, norm_nonneg (a j)])]
    · rw [← Complex.norm_conj (1 - conj (a l) * a j), map_sub, map_mul, Complex.conj_conj, map_one,
        mul_comm]
  have key2 : (∏ i, ∏ k ∈ Ioi i, ‖x k - x i‖ ^ 2) * ∏ j, ∏ l, ‖1 - conj (a l) * a j‖ ≤
      ∏ k, ∑ j, (1 - ‖a j‖ ^ 2) * ∏ l ∈ univ.erase j, ‖x k - a l‖ ^ 2 := by
    have hc : ∀ G : ℝ → ℝ, Continuous G → Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := fun G hG =>
      (hG.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := hc (fun ε : ℝ => (∏ i, ∏ k ∈ Ioi i, ‖x k - x i‖ ^ 2) *
      ∏ j : Fin N, ∏ l : Fin N, ‖1 - conj (a l + ε * (l : ℕ)) * (a j + ε * (j : ℕ))‖) (by fun_prop)
    have h2 := hc (fun ε : ℝ => ∏ k : Fin N, ∑ j : Fin N, (1 - ‖a j + ε * (j : ℕ)‖ ^ 2) *
      ∏ l ∈ univ.erase j, ‖x k - (a l + ε * (l : ℕ))‖ ^ 2) (by fun_prop)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1 h2
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j : Fin N, ‖a j + ε * (j : ℕ)‖ < 1 := by
      rw [eventually_all]
      intro j
      have h4 := hc (fun ε : ℝ => ‖a j + ε * (j : ℕ)‖) (by fun_prop)
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
      exact h4.eventually (gt_mem_nhds (ha j))
    filter_upwards [eventually_injective a, h3] with ε hε h4 using key _ h4 hε
  refine key2.trans_eq ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => sum_mul_prod_erase fun j => ?_
  refine pow_ne_zero _ (norm_ne_zero_iff.2 fun h => (ha j).ne ?_)
  rw [← sub_eq_zero.1 h, hx]

end LogGas

#print axioms LogGas.discriminant_inequality_line
#print axioms LogGas.discriminant_inequality_circle
