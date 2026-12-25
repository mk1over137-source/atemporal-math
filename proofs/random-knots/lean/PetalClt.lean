import Mathlib

/-!
# Convergence in law from characteristic functions

If the characteristic functions of a tight sequence of laws converge at every point, then the laws
converge. The central limit theorem follows for independent, identically distributed random vectors,
in the form that there is a limit law.
-/

namespace Petal

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A tight sequence converges if its characteristic functions converge at every point. -/
theorem exists_tendsto_of_charFun {μ : ℕ → ProbabilityMeasure E}
    (htight : IsTightMeasureSet {(μ n : Measure E) | n})
    (h : ∀ t : E, ∃ z, Tendsto (fun n ↦ charFun (μ n : Measure E) t) atTop (𝓝 z)) :
    ∃ μ₀ : ProbabilityMeasure E, Tendsto μ atTop (𝓝 μ₀) := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hc : IsCompact (closure {μ n | n}) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using htight)
  obtain ⟨μ₀, -, hμ₀⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  refine ⟨μ₀, ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_⟩
  obtain ⟨z, hz⟩ := h t
  have h1 : Tendsto (fun n ↦ charFun (μ n : Measure E) t) U (𝓝 (charFun (μ₀ : Measure E) t)) := by
    have h2 : Tendsto μ U (𝓝 μ₀) := hμ₀
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at h2
    simp_rw [charFun_eq_integral_innerProbChar]
    exact h2 (BoundedContinuousFunction.innerProbChar t)
  rwa [tendsto_nhds_unique h1 (hz.mono_left hU)]

/-- Random vectors converge in law if their characteristic functions converge to a function that is
continuous at zero. -/
theorem exists_tendstoInDistribution_of_charFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → E} (hS : ∀ n, AEMeasurable (S n) P) {f : E → ℂ}
    (hf : ContinuousAt f 0) (h : ∀ t, Tendsto (fun n ↦ charFun (P.map (S n)) t) atTop (𝓝 (f t))) :
    ∃ μ₀ : ProbabilityMeasure E,
      TendstoInDistribution S atTop id (fun _ ↦ P) (μ₀ : Measure E) := by
  let μ (n : ℕ) : ProbabilityMeasure E := ⟨P.map (S n), Measure.isProbabilityMeasure_map (hS n)⟩
  have htight : IsTightMeasureSet {(μ n : Measure E) | n} :=
    isTightMeasureSet_of_tendsto_charFun (μ := fun n ↦ (μ n : Measure E)) hf h
  obtain ⟨μ₀, hμ₀⟩ := exists_tendsto_of_charFun htight fun t ↦ ⟨_, h t⟩
  refine ⟨μ₀, hS, by fun_prop, ?_⟩
  convert! hμ₀ using 2
  exact congrArg 𝓝 (Subtype.ext Measure.map_id)

/-- The characteristic functions of the normalized sums of random vectors converge. This is the
central limit theorem of Mathlib for the inner products with `t`. -/
theorem tendsto_charFun_normalized_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → E} (hY : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (t : E) :
    Tendsto (fun n : ℕ ↦ charFun (P.map fun ω ↦
        (√n)⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • P[Y 0])) t) atTop
      (𝓝 (cexp (-(covarianceBilin (P.map (Y 0)) t t : ℝ) / 2))) := by
  have hm (n : ℕ) : AEMeasurable (Y n) P := (hident n).aemeasurable_fst
  have hν : IsProbabilityMeasure (P.map (Y 0)) := Measure.isProbabilityMeasure_map (hm 0)
  have hν2 : MemLp id 2 (P.map (Y 0)) := (memLp_map_measure_iff (by fun_prop) (hm 0)).2 hY
  let X (n : ℕ) (ω : Ω) : ℝ := ⟪Y n ω, t⟫
  have hXm (n : ℕ) : AEMeasurable (X n) P := (hm n).inner_const
  have hvar : Var[X 0; P] = covarianceBilin (P.map (Y 0)) t t := by
    rw [covarianceBilin_self hν2, variance_map (by fun_prop) (hm 0)]
    simp only [X, real_inner_comm t]
    rfl
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P) (X := X) (Y := id)
    (P' := gaussianReal 0 Var[X 0; P].toNNReal) ⟨by fun_prop, by simp⟩ (hY.inner_const t)
    (hindep.comp (fun _ x ↦ ⟪x, t⟫) fun _ ↦ by fun_prop)
    fun n ↦ (hident n).comp (u := fun x ↦ ⟪x, t⟫) (by fun_prop)
  have h1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 clt.tendsto) 1
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id, charFun_gaussianReal] at h1
  rw [← hvar]
  convert! h1 using 2 with n
  · have e (ω) : ⟪(√n)⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • P[Y 0]), t⟫
        = (√n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0]) := by
      simp only [X, inner_smul_left, inner_sub_left, sum_inner, RCLike.conj_to_real]
      congr 3
      rw [real_inner_comm, ← integral_inner (𝕜 := ℝ) (hY.integrable (by norm_num)) t]
      exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
    have hS := Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ hm k
    have hXs := Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ hXm k
    rw [charFun_apply, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [e]
  · simp [Real.coe_toNNReal _ (variance_nonneg _ _), neg_div]

/-- The central limit theorem for random vectors. -/
theorem exists_tendstoInDistribution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → E} (hY : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    ∃ μ₀ : ProbabilityMeasure E, TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√n)⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • P[Y 0]))
      atTop id (fun _ ↦ P) (μ₀ : Measure E) := by
  have hS (n : ℕ) : AEMeasurable
      (fun ω ↦ (√n)⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • P[Y 0])) P := by
    have := Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ (hident k).aemeasurable_fst
    fun_prop
  refine exists_tendstoInDistribution_of_charFun hS
    (f := fun t ↦ cexp (-(covarianceBilin (P.map (Y 0)) t t : ℝ) / 2)) ?_
    (tendsto_charFun_normalized_sum hY hindep hident)
  exact Continuous.continuousAt (by fun_prop)

/-- Characteristic functions are close if the variables are close in mean square. -/
theorem norm_integral_exp_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : Integrable (fun ω ↦ (X ω - Y ω) ^ 2) P) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ‖∫ ω, cexp (t * X ω * I) ∂P - ∫ ω, cexp (t * Y ω * I) ∂P‖
      ≤ |t| * (δ + (∫ ω, (X ω - Y ω) ^ 2 ∂P) / δ) := by
  have hb {Z : Ω → ℝ} (hZ : Measurable Z) : Integrable (fun ω ↦ cexp (t * Z ω * I)) P := by
    refine .of_bound (by fun_prop) 1 (.of_forall fun ω ↦ ?_)
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  rw [← integral_sub (hb hX) (hb hY)]
  have hint : Integrable (fun ω ↦ |t| * (δ + (X ω - Y ω) ^ 2 / δ)) P :=
    ((integrable_const δ).add (hXY.div_const δ)).const_mul _
  refine (norm_integral_le_of_norm_le hint (.of_forall fun ω ↦ ?_)).trans_eq ?_
  · have h1 : ‖cexp (t * X ω * I) - cexp (t * Y ω * I)‖ ≤ |t * X ω - t * Y ω| := by
      have e : cexp (t * X ω * I) - cexp (t * Y ω * I)
          = cexp ((t * Y ω : ℝ) * I) * (cexp (I * (t * X ω - t * Y ω : ℝ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        push_cast
        congr 2
        ring
      rw [e, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    refine h1.trans ?_
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    rw [← sub_le_iff_le_add', le_div_iff₀ hδ, ← sq_abs (X ω - Y ω)]
    nlinarith [sq_nonneg (|X ω - Y ω| - δ), abs_nonneg (X ω - Y ω)]
  · rw [integral_const_mul, integral_add (integrable_const _) (hXY.div_const _), integral_div]
    simp

/-- Real variables with bounded second moments converge in law if their characteristic functions
converge at every point. -/
theorem exists_tendstoInDistribution_of_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hX2 : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) P) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∫ ω, X n ω ^ 2 ∂P ≤ C)
    (h : ∀ t : ℝ, ∃ z, Tendsto (fun n ↦ ∫ ω, cexp (t * X n ω * I) ∂P) atTop (𝓝 z)) :
    ∃ μ₀ : ProbabilityMeasure ℝ,
      TendstoInDistribution X atTop id (fun _ ↦ P) (μ₀ : Measure ℝ) := by
  choose f hf using h
  have hf0 (t : ℝ) : ‖f t - 1‖ ≤ |t| * (1 + C) := by
    refine le_of_tendsto ((hf t).sub_const 1).norm ?_
    filter_upwards [hC] with n hn
    have h1 := norm_integral_exp_sub_le (hX n) measurable_const (Y := fun _ ↦ 0)
      (by simpa using hX2 n) t one_pos
    simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, integral_const,
      probReal_univ, one_smul, sub_zero, div_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) (abs_nonneg t))
  have hcont : ContinuousAt f 0 := by
    have hf1 : f 0 = 1 := by
      have := hf0 0
      rwa [abs_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    rw [ContinuousAt, hf1, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hf0 ?_
    have : Continuous fun t : ℝ ↦ |t| * (1 + C) := by fun_prop
    simpa using this.tendsto 0
  refine exists_tendstoInDistribution_of_charFun (fun n ↦ (hX n).aemeasurable) hcont fun t ↦ ?_
  refine (hf t).congr fun n ↦ ?_
  rw [charFun_apply_real, integral_map (hX n).aemeasurable (by fun_prop)]

/-- A sequence that is approximated by convergent sequences converges. -/
theorem exists_tendsto_of_approx {f : ℕ → ℂ} (h : ∀ ε > 0, ∃ g : ℕ → ℂ,
    (∃ z, Tendsto g atTop (𝓝 z)) ∧ ∀ᶠ n in atTop, ‖f n - g n‖ ≤ ε) :
    ∃ z, Tendsto f atTop (𝓝 z) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨g, ⟨z, hz⟩, hfg⟩ := h (ε / 5) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfg.and (Metric.tendsto_nhds.1 hz (ε / 5) (by positivity)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  have h2 := hN N le_rfl
  rw [← dist_eq_norm] at h1 h2
  have t1 := dist_triangle4 (f n) (g n) z (f N)
  have t2 := dist_triangle_left z (f N) (g N)
  rw [dist_comm (g N) (f N)] at t2
  linarith [h1.1, h1.2, h2.1, h2.2]

end Petal
