import Mathlib

/-!
# Fourier inversion with a uniform error

A sequence of functions on the box `(-π, π]^d` with a uniform Gaussian bound and a pointwise
limit at scale `n^{-1/2}` has Fourier integrals that converge at that scale, uniformly in the
frequency.
-/

namespace Writhe

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- The box `(-π, π]^d`. -/
def box (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi

theorem measurableSet_box : MeasurableSet (box d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem integrable_gaussian (κ : ℝ) (hκ : 0 < κ) :
    Integrable fun u : Fin d → ℝ => Real.exp (-(κ * ∑ i, u i ^ 2)) := by
  have h : (fun u : Fin d → ℝ => Real.exp (-(κ * ∑ i, u i ^ 2)))
      = fun u => ∏ i, Real.exp (-κ * u i ^ 2) := by
    ext u; rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]; simp only [neg_mul]
  rw [h]
  exact Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hκ

theorem eventually_mem_box (u : Fin d → ℝ) :
    ∀ᶠ n : ℕ in atTop, (1 / √(n : ℝ)) • u ∈ box d := by
  have h : Tendsto (fun n : ℕ => (1 / √(n : ℝ)) • u) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).smul_const u
    simpa using this
  refine h.eventually ?_
  have : box d ∈ 𝓝 (0 : Fin d → ℝ) := by
    refine set_pi_mem_nhds Set.finite_univ fun i _ => Ioc_mem_nhds ?_ ?_ <;>
      simp [Real.pi_pos]
  exact this

/-- Restricted to the box and rescaled, the functions converge in `L¹`. -/
theorem tendsto_rescaled (ψ : ℕ → (Fin d → ℝ) → ℂ) (g : (Fin d → ℝ) → ℂ)
    (hψ : ∀ n, Continuous (ψ n)) (hg : Continuous g) (n₀ : ℕ) (C κ : ℝ) (hκ : 0 < κ)
    (hbound : ∀ n ≥ n₀, ∀ θ ∈ box d, ‖ψ n θ‖ ≤ C * Real.exp (-(n * κ * ∑ i, θ i ^ 2)))
    (hlim : ∀ u, Tendsto (fun n : ℕ => ψ n ((1 / √(n : ℝ)) • u)) atTop (𝓝 (g u))) :
    Integrable g ∧
    (∀ n ≥ max n₀ 1, Integrable fun u => (box d).indicator (ψ n) ((1 / √(n : ℝ)) • u)) ∧
    Tendsto (fun n : ℕ => ∫ u, ‖(box d).indicator (ψ n) ((1 / √(n : ℝ)) • u) - g u‖)
      atTop (𝓝 0) := by
  set S : (Fin d → ℝ) → ℝ := fun u => ∑ i, u i ^ 2 with hS
  set G : ℕ → (Fin d → ℝ) → ℂ := fun n => (box d).indicator (ψ n) with hG
  have hGm (n : ℕ) : Measurable (G n) := (hψ n).measurable.indicator measurableSet_box
  have scale (n : ℕ) (hn : 0 < n) (u : Fin d → ℝ) :
      (n : ℝ) * κ * S ((1 / √(n : ℝ)) • u) = κ * S u := by
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : S ((1 / √(n : ℝ)) • u) = (1 / √(n : ℝ)) ^ 2 * S u := by
      simp only [hS, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [h1, div_pow, Real.sq_sqrt h0.le]
    field_simp
  have hC : 0 ≤ C := by
    have h1 := hbound n₀ le_rfl 0 (by
      intro i _; simp [Real.pi_pos, Real.pi_pos.le])
    have h2 : 0 ≤ C * Real.exp (-(n₀ * κ * ∑ i, (0 : Fin d → ℝ) i ^ 2)) := (norm_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_left h2 (Real.exp_pos _)
  have b1 : ∀ n ≥ max n₀ 1, ∀ u, ‖G n ((1 / √(n : ℝ)) • u)‖ ≤ C * Real.exp (-(κ * S u)) := by
    intro n hn u
    by_cases h : (1 / √(n : ℝ)) • u ∈ box d
    · simp only [hG, Set.indicator_of_mem h]
      have := hbound n (le_of_max_le_left hn) _ h
      rwa [scale n (le_of_max_le_right hn)] at this
    · simp only [hG, Set.indicator_of_notMem h, norm_zero]; positivity
  have lim (u : Fin d → ℝ) : Tendsto (fun n : ℕ => G n ((1 / √(n : ℝ)) • u)) atTop (𝓝 (g u)) := by
    refine (hlim u).congr' ?_
    filter_upwards [eventually_mem_box u] with n hn
    simp only [hG, Set.indicator_of_mem hn]
  have b2 (u : Fin d → ℝ) : ‖g u‖ ≤ C * Real.exp (-(κ * S u)) := by
    refine le_of_tendsto (lim u).norm ?_
    filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn using b1 n hn u
  have int0 := (integrable_gaussian (d := d) κ hκ).const_mul C
  have intg : Integrable g := int0.mono' hg.aestronglyMeasurable (ae_of_all _ b2)
  have intG (n : ℕ) (hn : n ≥ max n₀ 1) : Integrable fun u => G n ((1 / √(n : ℝ)) • u) :=
    int0.mono' ((hGm n).comp (measurable_const_smul _)).aestronglyMeasurable
      (ae_of_all _ (b1 n hn))
  refine ⟨intg, intG, ?_⟩
  have := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Fin d → ℝ)))
    (F := fun (n : ℕ) u => ‖G n ((1 / √(n : ℝ)) • u) - g u‖) (f := fun _ => (0 : ℝ)) (l := atTop)
    (fun u => 2 * (C * Real.exp (-(κ * S u))))
    (Eventually.of_forall fun n => (((hGm n).comp (measurable_const_smul _)).sub
      hg.measurable).norm.aestronglyMeasurable) ?_ (int0.const_mul 2) (ae_of_all _ fun u => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
    refine ae_of_all _ fun u => ?_
    rw [norm_norm]
    linarith [norm_sub_le (G n ((1 / √(n : ℝ)) • u)) (g u), b1 n hn u, b2 u]
  · have := ((lim u).sub_const (g u)).norm
    simpa using this

/-- The rescaling of the integral over the box. -/
theorem integral_box_scale (ψ e : (Fin d → ℝ) → ℂ) {n : ℕ} (hs : 0 < √(n : ℝ)) :
    ((√(n : ℝ) ^ d : ℝ) : ℂ) * (∫ θ in box d, e θ * ψ θ)
      = ∫ u, e ((1 / √(n : ℝ)) • u) * (box d).indicator ψ ((1 / √(n : ℝ)) • u) := by
  rw [← integral_indicator measurableSet_box]
  have h1 : (box d).indicator (fun θ => e θ * ψ θ)
      = fun θ => e θ * (box d).indicator ψ θ := by
    ext θ
    by_cases h : θ ∈ box d <;> simp [h]
  rw [h1, Measure.integral_comp_smul volume (fun θ => e θ * (box d).indicator ψ θ),
    Module.finrank_fin_fun, one_div, inv_pow, inv_inv, abs_of_pos (by positivity),
    Complex.real_smul]

/-- The uniform inversion estimate. -/
theorem uniform_inversion (ψ : ℕ → (Fin d → ℝ) → ℂ) (g : (Fin d → ℝ) → ℂ)
    (hψ : ∀ n, Continuous (ψ n)) (hg : Continuous g) (n₀ : ℕ) (C κ : ℝ) (hκ : 0 < κ)
    (hbound : ∀ n ≥ n₀, ∀ θ ∈ box d, ‖ψ n θ‖ ≤ C * Real.exp (-(n * κ * ∑ i, θ i ^ 2)))
    (hlim : ∀ u, Tendsto (fun n : ℕ => ψ n ((1 / √(n : ℝ)) • u)) atTop (𝓝 (g u)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ e : (Fin d → ℝ) → ℂ, Measurable e → (∀ θ, ‖e θ‖ ≤ 1) →
      ‖((√(n : ℝ) ^ d : ℝ) : ℂ) * (∫ θ in box d, e θ * ψ n θ)
        - ∫ u, e ((1 / √(n : ℝ)) • u) * g u‖ ≤ ε := by
  obtain ⟨intg, intG, main⟩ := tendsto_rescaled ψ g hψ hg n₀ C κ hκ hbound hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (main.eventually_le_const hε)
  refine ⟨max N (max n₀ 1), fun n hn e he1 he2 => ?_⟩
  have hn1 : n ≥ max n₀ 1 := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le one_pos (le_of_max_le_right hn1)
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have ibd (f : (Fin d → ℝ) → ℂ) (hf : Integrable f) :
      Integrable fun u => e ((1 / √(n : ℝ)) • u) * f u :=
    hf.bdd_mul (c := 1) (f := fun u => e ((1 / √(n : ℝ)) • u))
      (he1.comp (measurable_const_smul (1 / √(n : ℝ)))).aestronglyMeasurable
      (ae_of_all _ fun u => he2 _)
  rw [integral_box_scale (ψ n) e hs, ← integral_sub (ibd _ (intG n hn1)) (ibd _ intg)]
  calc _ ≤ ∫ u, ‖e ((1 / √(n : ℝ)) • u) * (box d).indicator (ψ n) ((1 / √(n : ℝ)) • u)
          - e ((1 / √(n : ℝ)) • u) * g u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, ‖(box d).indicator (ψ n) ((1 / √(n : ℝ)) • u) - g u‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((intG n hn1).sub intg).norm (ae_of_all _ fun u => ?_)
        simp only
        rw [← mul_sub, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (he2 _)
    _ ≤ ε := hN n (le_of_max_le_left hn)

/-! ### Orthogonality -/

theorem integral_character (k : ℤ) :
    ∫ θ in Set.Ioc (-Real.pi) Real.pi, Complex.exp (((θ * k : ℝ) : ℂ) * Complex.I)
      = if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h; simp; ring
  · have hk : (k : ℂ) * Complex.I ≠ 0 := by simp [h]
    have h1 : (fun θ : ℝ => Complex.exp (((θ * k : ℝ) : ℂ) * Complex.I))
        = fun θ : ℝ => Complex.exp ((k : ℂ) * Complex.I * θ) := by
      ext θ; push_cast; ring_nf
    rw [h1, integral_exp_mul_complex hk, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩

theorem integral_box_character (z : Fin d → ℤ) :
    ∫ θ in box d, Complex.exp (((∑ i, θ i * z i : ℝ) : ℂ) * Complex.I)
      = if z = 0 then (((2 * Real.pi) ^ d : ℝ) : ℂ) else 0 := by
  have h1 : (fun θ : Fin d → ℝ => Complex.exp (((∑ i, θ i * z i : ℝ) : ℂ) * Complex.I))
      = fun θ => ∏ i, Complex.exp (((θ i * z i : ℝ) : ℂ) * Complex.I) := by
    ext θ; rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [h1, box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i (t : ℝ) => Complex.exp (((t * z i : ℝ) : ℂ) * Complex.I))]
  simp only [integral_character]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-! ### Gaussian integrals -/

/-- The Fourier transform of a one-dimensional Gaussian. -/
theorem integral_gaussian_one (q a : ℝ) (hq : 0 < q) :
    ∫ v : ℝ, Complex.exp (((-(v * a) : ℝ) : ℂ) * Complex.I)
        * ((Real.exp (-(q * v ^ 2) / 2) : ℝ) : ℂ)
      = ((√(2 * Real.pi / q) * Real.exp (-a ^ 2 / (2 * q)) : ℝ) : ℂ) := by
  have h1 := fourierIntegral_gaussian (b := ((q / 2 : ℝ) : ℂ)) (by simpa using by linarith)
    ((-a : ℝ) : ℂ)
  have h2 : (((Real.pi : ℝ) : ℂ) / ((q / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
      = ((√(2 * Real.pi / q) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 2; field_simp
  rw [h2] at h1
  rw [Complex.ofReal_mul]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun v => ?_)) (h1.trans ?_)
  · simp only
    push_cast
    ring_nf
  · push_cast
    congr 2
    field_simp
    ring

/-- The same for a diagonal quadratic form in several variables. -/
theorem integral_gaussian_pi (q a : Fin d → ℝ) (hq : ∀ i, 0 < q i) :
    ∫ v : Fin d → ℝ, Complex.exp (((-(∑ i, v i * a i) : ℝ) : ℂ) * Complex.I)
        * ((Real.exp (-(∑ i, q i * v i ^ 2) / 2) : ℝ) : ℂ)
      = ((∏ i, (√(2 * Real.pi / q i) * Real.exp (-a i ^ 2 / (2 * q i))) : ℝ) : ℂ) := by
  have h1 : (fun v : Fin d → ℝ => Complex.exp (((-(∑ i, v i * a i) : ℝ) : ℂ) * Complex.I)
        * ((Real.exp (-(∑ i, q i * v i ^ 2) / 2) : ℝ) : ℂ))
      = fun v => ∏ i, (Complex.exp (((-(v i * a i) : ℝ) : ℂ) * Complex.I)
        * ((Real.exp (-(q i * v i ^ 2) / 2) : ℝ) : ℂ)) := by
    ext v
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod, ← Real.exp_sum,
      ← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
      Finset.sum_neg_distrib]
  rw [h1, integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) =>
    Complex.exp (((-(t * a i) : ℝ) : ℂ) * Complex.I) * ((Real.exp (-(q i * t ^ 2) / 2) : ℝ) : ℂ)),
    Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => integral_gaussian_one _ _ (hq i)

end Writhe
