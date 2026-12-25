import WritheApplication

/-!
# The families used in the paper

The three-dimensional family gives the joint law of `(M, ξ, λ)`. A one-dimensional family gives
the law of one integer combination of the three.
-/

namespace Writhe

open MeasureTheory Filter Topology

/-! ### Lower bounds for the gap -/

theorem norm_cis_sub_one_sq (r : ℝ) : ‖cis r - 1‖ ^ 2 = 2 - 2 * Real.cos r := by
  rw [Complex.sq_norm, Complex.normSq_apply, cis, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq r]

theorem sq_le_norm_cis (r : ℝ) (hr : r ∈ Set.Ioc (-Real.pi) Real.pi) :
    r ^ 2 / 4 ≤ ‖cis r - 1‖ ^ 2 := by
  have hπ := Real.pi_pos
  have h1 := Real.mul_abs_le_abs_sin (x := r / 2)
    (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have h2 : |r| / 4 ≤ |Real.sin (r / 2)| := by
    refine le_trans ?_ h1
    rw [abs_div, abs_two, show 2 / Real.pi * (|r| / 2) = |r| / Real.pi by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg r) hπ Real.pi_le_four
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [sq_abs, div_pow, sq_abs] at h3
  have h4 : Real.cos r = 1 - 2 * Real.sin (r / 2) ^ 2 := by
    rw [← Real.cos_sq_add_sin_sq (r / 2)]
    nth_rewrite 1 [show r = 2 * (r / 2) by ring]
    rw [Real.cos_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq (r / 2)]
  rw [norm_cis_sub_one_sq, h4]
  linarith

/-- The parameters for the joint law. In these coordinates the only resonance point is `0`. -/
noncomputable def joint : Family 3 where
  toFun θ := ⟨θ 0 / 2, θ 1 - θ 2 / 2, θ 2 / 2⟩
  scale t u := by simp only [Param.scale, Pi.smul_apply, smul_eq_mul]; congr 1 <;> ring
  cont_μ := by fun_prop
  cont_β := by fun_prop
  cont_γ := by fun_prop
  κ := 1 / 4
  pos := by norm_num
  gap θ hθ := by
    have h0 := sq_le_norm_cis _ (hθ 0 (Set.mem_univ _))
    have h1 := sq_le_norm_cis _ (hθ 1 (Set.mem_univ _))
    have h2 := sq_le_norm_cis _ (hθ 2 (Set.mem_univ _))
    rw [Fin.sum_univ_three]
    simp only [Param.gap]
    rw [show 2 * (θ 0 / 2) = θ 0 by ring, show θ 1 - θ 2 / 2 + θ 2 / 2 = θ 1 by ring,
      show 2 * (θ 2 / 2) = θ 2 by ring]
    nlinarith [norm_nonneg (cis (θ 0) - 1), norm_nonneg (cis (θ 1) - 1),
      norm_nonneg (cis (θ 2) - 1),
      mul_nonneg (norm_nonneg (cis (θ 0) - 1)) (norm_nonneg (cis (θ 1) - 1)),
      mul_nonneg (norm_nonneg (cis (θ 0) - 1)) (norm_nonneg (cis (θ 2) - 1)),
      mul_nonneg (norm_nonneg (cis (θ 1) - 1)) (norm_nonneg (cis (θ 2) - 1))]

/-- The parameters for the law of `aM + bξ + gλ`. -/
noncomputable def line (a b g K : ℝ) (hK : 0 < K)
    (h : ∀ r : ℝ, ‖cis r - 1‖ ≤ K * (⟨r * a, r * b, r * g⟩ : Param).gap) : Family 1 where
  toFun θ := ⟨θ 0 * a, θ 0 * b, θ 0 * g⟩
  scale t u := by simp only [Param.scale, Pi.smul_apply, smul_eq_mul]; congr 1 <;> ring
  cont_μ := by fun_prop
  cont_β := by fun_prop
  cont_γ := by fun_prop
  κ := 1 / (4 * K ^ 2)
  pos := by positivity
  gap θ hθ := by
    have h0 := sq_le_norm_cis _ (hθ 0 (Set.mem_univ _))
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (h (θ 0)) 2
    rw [Fin.sum_univ_one, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    rw [mul_pow] at h1
    linarith

theorem cis_sub_one_nat (r : ℝ) (k : ℕ) : ‖cis (k * r) - 1‖ ≤ k * ‖cis r - 1‖ := by
  induction k with
  | zero => simp [cis_zero]
  | succ k ih =>
    have := cis_sub_one_add (k * r) r
    rw [show ((k + 1 : ℕ) : ℝ) * r = k * r + r by push_cast; ring]
    push_cast
    linarith

/-! ### Gaussian integrals -/

/-- The product of the three normalizing constants. -/
theorem sqrt_product :
    √(2 * Real.pi / (2 / 3)) * √(2 * Real.pi / (1 / 3)) * √(2 * Real.pi / (2 / 3))
    = 3 / 2 * √3 * √(2 * Real.pi) ^ 3 := by
  have hπ := Real.pi_pos
  rw [mul_right_comm, Real.mul_self_sqrt (by positivity),
    show 2 * Real.pi / (1 / 3) = 3 * (2 * Real.pi) by ring, Real.sqrt_mul (by norm_num)]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
  calc _ = 3 / 2 * √3 * (2 * Real.pi) * √(2 * Real.pi) := by ring
    _ = 3 / 2 * √3 * √(2 * Real.pi) ^ 2 * √(2 * Real.pi) := by rw [this]
    _ = _ := by ring

/-- The coordinates in which the quadratic form of the joint law is diagonal. -/
def diagonalize : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 1, 1, 1; 0, 0, 2]

theorem integral_diagonalize (f : (Fin 3 → ℝ) → ℂ) (hf : Continuous f) :
    ∫ u, f u = (4 : ℝ) • ∫ v, f (Matrix.toLin' diagonalize v) := by
  have hdet : diagonalize.det = 4 := by simp [diagonalize, Matrix.det_fin_three]; norm_num
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := diagonalize)
    (by rw [hdet]; norm_num)
  rw [← integral_map (φ := Matrix.toLin' diagonalize)
    (LinearMap.continuous_of_finiteDimensional _).aemeasurable hf.aestronglyMeasurable, h1,
    integral_smul_measure, hdet, ENNReal.toReal_ofReal (abs_nonneg _), smul_smul]
  norm_num

/-- The density of the joint law. -/
theorem joint_gaussian (a : Fin 3 → ℝ) :
    ∫ u, cis (-∑ i, u i * a i) * ((Real.exp (-(joint.toFun u).Q / 2) : ℝ) : ℂ)
      = ((2 * Real.pi) ^ 3 * (6 * √3 / √(2 * Real.pi) ^ 3 *
          Real.exp (-(6 * a 1 ^ 2 + 3 * (2 * a 2 + a 1) ^ 2 + 3 * (2 * a 0 + a 1) ^ 2) / 4))
          : ℝ) := by
  set f : (Fin 3 → ℝ) → ℂ := fun u =>
    cis (-∑ i, u i * a i) * ((Real.exp (-(joint.toFun u).Q / 2) : ℝ) : ℂ) with hf
  have hfc : Continuous f := by
    simp only [hf, cis, joint, Param.Q]; fun_prop
  have h3 : ∀ v, f (Matrix.toLin' diagonalize v) =
      Complex.exp (((-(∑ i, v i * (![2 * a 0 + a 1, a 1, 2 * a 2 + a 1] : Fin 3 → ℝ) i) : ℝ) : ℂ)
        * Complex.I) * ((Real.exp (-(∑ i, (![2 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ) i * v i ^ 2) / 2)
          : ℝ) : ℂ) := by
    intro v
    simp only [hf, cis, joint, Param.Q, Matrix.toLin'_apply, diagonalize, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    congr 3
    · congr 1
      simp
      ring
    · simp
      ring
  have h4 := integral_gaussian_pi ![2 / 3, 1 / 3, 2 / 3] ![2 * a 0 + a 1, a 1, 2 * a 2 + a 1]
    (by intro i; fin_cases i <;> simp)
  rw [integral_diagonalize f hfc]
  simp only [h3]
  rw [h4, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [Fin.prod_univ_three]
  have hπ := Real.pi_pos
  have e1 := sqrt_product
  have e2 : (2 * Real.pi) ^ 3 = √(2 * Real.pi) ^ 3 * √(2 * Real.pi) ^ 3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    calc _ = (√(2 * Real.pi) ^ 2) ^ 3 := by rw [this]
      _ = _ := by ring
  have e3 : Real.exp (-(6 * a 1 ^ 2 + 3 * (2 * a 2 + a 1) ^ 2 + 3 * (2 * a 0 + a 1) ^ 2) / 4)
      = Real.exp (-(2 * a 0 + a 1) ^ 2 / (2 * (2 / 3))) * Real.exp (-(a 1) ^ 2 / (2 * (1 / 3)))
        * Real.exp (-(2 * a 2 + a 1) ^ 2 / (2 * (2 / 3))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e4 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [e2, e3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set E0 := Real.exp (-(2 * a 0 + a 1) ^ 2 / (2 * (2 / 3)))
  set E1 := Real.exp (-(a 1) ^ 2 / (2 * (1 / 3)))
  set E2 := Real.exp (-(2 * a 2 + a 1) ^ 2 / (2 * (2 / 3)))
  field_simp
  field_simp at e1
  linear_combination (2 * E0 * E1 * E2) * e1

/-- The density of a one-dimensional law. -/
theorem line_gaussian (a b g K : ℝ) (hK h) (hq : 0 < (⟨a, b, g⟩ : Param).Q) (y : Fin 1 → ℝ) :
    ∫ u, cis (-∑ i, u i * y i) * ((Real.exp (-((line a b g K hK h).toFun u).Q / 2) : ℝ) : ℂ)
      = ((2 * Real.pi) ^ 1 * (1 / √(2 * Real.pi * (⟨a, b, g⟩ : Param).Q) *
          Real.exp (-(y 0) ^ 2 / (2 * (⟨a, b, g⟩ : Param).Q))) : ℝ) := by
  set q := (⟨a, b, g⟩ : Param).Q with hqd
  have h4 := integral_gaussian_pi (fun _ : Fin 1 => q) y fun _ => hq
  have h5 : ∀ u : Fin 1 → ℝ, ((line a b g K hK h).toFun u).Q = ∑ i, q * u i ^ 2 := by
    intro u
    simp only [line, Param.Q, Fin.sum_univ_one, hqd]
    ring
  simp only [h5, cis]
  rw [h4, Fin.prod_univ_one]
  congr 1
  have hπ := Real.pi_pos
  rw [← mul_assoc]
  congr 1
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
  have e4 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have e5 : 0 < √q := Real.sqrt_pos.2 hq
  field_simp
  linarith

end Writhe
