import LogGas.SharpLine

/-!
# Any law costs at least as much as the comonotone law, for `-log |x|` on the line

There is no regularity assumption on the one-particle measure: atoms and gaps are allowed, only the
logarithmic moment is finite.  For `|x| ≤ R` the kernel `log (R / |x|) - 1 + |x| / R` is the integral
of `ℓ⁻² (ℓ - |x|)₊` over `ℓ ∈ (0, R]`, and `(ℓ - |x - y|)₊` counts the windows `(s, s + ℓ]` that
contain `x` and `y`.  In each window the comonotone law has the smallest number of pairs.
-/

open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped ENNReal

namespace LogGas

variable {N : ℕ}

/-! ### One window -/

theorem measurable_window_right (z : ℝ × ℝ) : Measurable (window z) :=
  measurable_window.comp (by fun_prop : Measurable fun x : ℝ => (z, x))

theorem measurable_window_comp {α : Type*} [MeasurableSpace α] {s t x : α → ℝ} (hs : Measurable s)
    (ht : Measurable t) (hx : Measurable x) : Measurable fun a => window (s a, t a) (x a) :=
  measurable_window.comp ((hs.prodMk ht).prodMk hx)

theorem window_nonneg (z : ℝ × ℝ) (x : ℝ) : 0 ≤ window z x := by
  unfold window
  split_ifs <;> norm_num

theorem integrable_window_pair (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P] (z : ℝ × ℝ)
    (i j : Fin N) : Integrable (fun x => window z (x i) * window z (x j)) P := by
  refine Integrable.of_bound (((measurable_window_right z).comp (measurable_pi_apply i)).mul
    ((measurable_window_right z).comp (measurable_pi_apply j))).aestronglyMeasurable (1 * 1)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul (abs_window_le _ _) (abs_window_le _ _) (abs_nonneg _) zero_le_one

theorem lintegral_window_pairs (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P] (z : ℝ × ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, ENNReal.ofReal (window z (x i) * window z (x j)) ∂P =
      ENNReal.ofReal (∫ x, ((∑ i, window z (x i)) ^ 2 - ∑ i, window z (x i)) ∂P) := by
  have h0 : ∀ (x : Fin N → ℝ) i j, 0 ≤ window z (x i) * window z (x j) := fun x i j =>
    mul_nonneg (window_nonneg _ _) (window_nonneg _ _)
  have h1 : ∀ i j, ∫⁻ x, ENNReal.ofReal (window z (x i) * window z (x j)) ∂P =
      ENNReal.ofReal (∫ x, window z (x i) * window z (x j) ∂P) := fun i j =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_window_pair P z i j)
      (Eventually.of_forall fun x => h0 x i j)).symm
  have h2 : ∀ i j, 0 ≤ ∫ x, window z (x i) * window z (x j) ∂P := fun i j =>
    MeasureTheory.integral_nonneg fun x => h0 x i j
  simp only [h1, ← sum_sum_erase_window]
  rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_window_pair P z i j,
    ENNReal.ofReal_sum_of_nonneg fun i _ => MeasureTheory.integral_nonneg fun x =>
      Finset.sum_nonneg fun j _ => h0 x i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ => integrable_window_pair P z i j,
    ENNReal.ofReal_sum_of_nonneg fun j _ => h2 i j]

/-- If the number of points in the window is almost surely `q` or `q + 1` under `Q`, then `Q` has the
smallest expected number of pairs among the laws with the same one-particle measure. -/
theorem window_pairs_le {P Q : Measure (Fin N → ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hP : ∑ i, P.map (fun x => x i) = ν)
    (hQ : ∑ i, Q.map (fun x => x i) = ν) (z : ℝ × ℝ) (q : ℤ)
    (hq : ∀ᵐ x ∂Q, (∑ i, window z (x i) - q) * (∑ i, window z (x i) - q - 1) = 0) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, ENNReal.ofReal (window z (x i) * window z (x j)) ∂Q ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∫⁻ x, ENNReal.ofReal (window z (x i) * window z (x j)) ∂P := by
  rw [lintegral_window_pairs, lintegral_window_pairs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hwν : Integrable (window z) ν := Integrable.of_bound
    (measurable_window_right z).aestronglyMeasurable 1 (Eventually.of_forall fun x => abs_window_le z x)
  obtain ⟨p1, p2⟩ := sum_integral_marginal hP (measurable_window_right z) hwν
  obtain ⟨q1, q2⟩ := sum_integral_marginal hQ (measurable_window_right z) hwν
  have hlin : ∀ (R : Measure (Fin N → ℝ)) [IsProbabilityMeasure R],
      (∀ i, Integrable (fun x => window z (x i)) R) →
      ∑ i, ∫ x, window z (x i) ∂R = ∫ x, window z x ∂ν →
      Integrable (fun x : Fin N → ℝ => 2 * (q : ℝ) * ∑ i, window z (x i) - (q ^ 2 + q)) R ∧
      ∫ x, (2 * (q : ℝ) * ∑ i, window z (x i) - (q ^ 2 + q)) ∂R =
        2 * q * (∫ x, window z x ∂ν) - (q ^ 2 + q) := fun R _ r1 r2 => by
    have r3 : Integrable (fun x : Fin N → ℝ => 2 * (q : ℝ) * ∑ i, window z (x i)) R :=
      (integrable_finsetSum _ fun i _ => r1 i).const_mul _
    refine ⟨r3.sub (integrable_const _), ?_⟩
    rw [MeasureTheory.integral_sub r3 (integrable_const _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ => r1 i, r2]
    simp
  obtain ⟨p3, p4⟩ := hlin P p1 p2
  obtain ⟨_, q4⟩ := hlin Q q1 q2
  have e1 : ∫ x, ((∑ i, window z (x i)) ^ 2 - ∑ i, window z (x i)) ∂Q =
      ∫ x, (2 * (q : ℝ) * ∑ i, window z (x i) - (q ^ 2 + q)) ∂Q := by
    refine integral_congr_ae ?_
    filter_upwards [hq] with x hx
    linear_combination hx
  rw [e1, q4, ← p4]
  refine integral_mono p3 ?_ fun x => ?_
  · simp only [← sum_sum_erase_window]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_window_pair P z i j
  · simp only
    rw [exists_int_sum_window]
    have := int_mul_sub_one_nonneg ((Finset.univ.filter fun i => z.1 < x i ∧ x i ≤ z.2).card - q)
    push_cast at this ⊢
    linarith

/-! ### The kernel -/

theorem lintegral_window (x y l : ℝ) :
    ∫⁻ s, ENNReal.ofReal (window (s, s + l) x * window (s, s + l) y) =
      ENNReal.ofReal (l - |x - y|) := by
  have h : ∀ s, ENNReal.ofReal (window (s, s + l) x * window (s, s + l) y) =
      (Ico (max x y - l) (min x y)).indicator 1 s := fun s => by
    by_cases hs : s ∈ Ico (max x y - l) (min x y)
    · obtain ⟨h1, h2⟩ := hs
      have h3 := lt_min_iff.1 h2
      have h4 := max_le_iff.1 (sub_le_iff_le_add.1 h1)
      rw [indicator_of_mem (show s ∈ Ico (max x y - l) (min x y) from ⟨h1, h2⟩)]
      simp [window, h3.1, h3.2, h4.1, h4.2]
    · rw [indicator_of_notMem hs]
      by_cases hx : s < x ∧ x ≤ s + l
      · by_cases hy : s < y ∧ y ≤ s + l
        · exact absurd ⟨sub_le_iff_le_add.2 (max_le hx.2 hy.2), lt_min hx.1 hy.1⟩ hs
        · simp [window, hy]
      · simp [window, hx]
  simp only [h]
  rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, ← max_sub_min_eq_abs, max_comm x y,
    min_comm x y]
  congr 1
  ring

/-- The truncated logarithm `∫_0^R ℓ⁻² (ℓ - a)₊ dℓ`. -/
noncomputable def hatLog (R a : ℝ) : ℝ≥0∞ :=
  ∫⁻ l in Ioc 0 R, ENNReal.ofReal (1 / l ^ 2) * ENNReal.ofReal (l - a)

theorem hatLog_of_le {R a : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    hatLog R a = ENNReal.ofReal (log R - log a - 1 + a / R) := by
  have hR := ha.trans_le haR
  have h1 : hatLog R a = ∫⁻ l in Ioc a R, ENNReal.ofReal ((l - a) / l ^ 2) := by
    rw [hatLog, ← Ioc_union_Ioc_eq_Ioc ha.le haR, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc
      fun l hl => ?_, lintegral_zero, zero_add]
    · refine lintegral_congr fun l => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · simp only
      rw [ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hl.2), mul_zero]
  have hc : ContinuousOn (fun l : ℝ => (l - a) / l ^ 2) (uIcc a R) := by
    have c1 : Continuous fun l : ℝ => l - a := by fun_prop
    have c2 : Continuous fun l : ℝ => l ^ 2 := by fun_prop
    refine c1.continuousOn.div c2.continuousOn fun l hl => ?_
    rw [uIcc_of_le haR] at hl
    exact pow_ne_zero 2 (ha.trans_le hl.1).ne'
  have h2 : ∫ l in a..R, (l - a) / l ^ 2 = log R - log a - 1 + a / R := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun l => log l + a / l) (fun l hl => ?_)
      hc.intervalIntegrable]
    · field_simp
      ring
    · rw [uIcc_of_le haR] at hl
      have hl0 : l ≠ 0 := (ha.trans_le hl.1).ne'
      have h3 : HasDerivAt (fun l => log l + a / l) (l⁻¹ + a * -(l ^ 2)⁻¹) l := by
        simp only [div_eq_mul_inv]
        exact (hasDerivAt_log hl0).fun_add ((hasDerivAt_inv hl0).const_mul a)
      refine h3.congr_deriv ?_
      field_simp
      ring
  rw [h1, ← h2, intervalIntegral.integral_of_le haR, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le haR).1 hc.intervalIntegrable)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
  exact div_nonneg (sub_nonneg.2 hl.1.le) (sq_nonneg _)

theorem hatLog_of_gt {R a : ℝ} (haR : R < a) : hatLog R a = 0 := by
  rw [hatLog, setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun l hl => ?_,
    lintegral_zero]
  simp only
  rw [ENNReal.ofReal_eq_zero.2 (show l - a ≤ 0 by linarith [hl.2]), mul_zero]

theorem hatLog_zero {R : ℝ} (hR : 0 < R) : hatLog R 0 = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  set a := R * exp (-(r + 1)) with ha
  have ha0 : 0 < a := mul_pos hR (exp_pos _)
  have haR : a ≤ R := by
    refine mul_le_of_le_one_right hR.le (exp_le_one_iff.2 ?_)
    have := r.2
    linarith
  have h1 : hatLog R a ≤ hatLog R 0 := by
    refine lintegral_mono fun l => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    linarith
  refine le_trans ?_ h1
  rw [hatLog_of_le ha0 haR, ha, log_mul hR.ne' (exp_pos _).ne', log_exp, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 < R * exp (-(r + 1)) / R := div_pos (mul_pos hR (exp_pos _)) hR
  linarith

/-- The real form of `hatLog`. -/
noncomputable def hatReal (R a : ℝ) : ℝ := if a ≤ R then log R - log a - 1 + a / R else 0

theorem hatReal_nonneg {R a : ℝ} (ha : 0 < a) : 0 ≤ hatReal R a := by
  unfold hatReal
  split_ifs with h
  · have hR := ha.trans_le h
    have h1 := one_sub_inv_le_log_of_pos (div_pos hR ha)
    rw [log_div hR.ne' ha.ne', inv_div] at h1
    linarith
  · exact le_rfl

theorem hatLog_eq {R a : ℝ} (ha : 0 < a) : hatLog R a = ENNReal.ofReal (hatReal R a) := by
  unfold hatReal
  split_ifs with h
  · exact hatLog_of_le ha h
  · rw [hatLog_of_gt (not_le.1 h), ENNReal.ofReal_zero]

/-- The difference between the truncated kernel and the logarithm. -/
noncomputable def hatError (R a : ℝ) : ℝ := hatReal R a + 1 - log R + log a

theorem measurable_hatError (R : ℝ) : Measurable (hatError R) := by
  unfold hatError hatReal
  exact ((((((measurable_const.sub measurable_log).sub measurable_const).add
    (measurable_id.div_const R)).ite measurableSet_Iic measurable_const).add measurable_const).sub
      measurable_const).add measurable_log

theorem hatError_mem {R a : ℝ} (hR : 1 ≤ R) (ha : 0 < a) :
    0 ≤ hatError R a ∧ hatError R a ≤ 1 + log (1 + a) := by
  have h0 : 0 < R := by linarith
  have h1 : 0 ≤ log (1 + a) := log_nonneg (by linarith)
  unfold hatError hatReal
  split_ifs with h
  · have h2 : a / R ≤ 1 := (div_le_one h0).2 h
    have h3 : 0 < a / R := div_pos ha h0
    constructor <;> linarith
  · have h2 := log_le_log h0 (not_le.1 h).le
    have h3 := log_nonneg hR
    have h4 := log_le_log ha (show a ≤ 1 + a by linarith)
    constructor <;> linarith

theorem tendsto_hatError {a : ℝ} : Tendsto (fun R => hatError R a) atTop (𝓝 0) := by
  have h : (fun R => a / R) =ᶠ[atTop] fun R => hatError R a := by
    filter_upwards [eventually_ge_atTop a] with R hR
    rw [hatError, hatReal, ite_eq_left hR]
    ring
  exact (tendsto_const_nhds.div_atTop tendsto_id).congr' h

/-! ### The truncated energy -/

theorem lintegral_hatLog (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P] (R : ℝ) (i j : Fin N) :
    ∫⁻ x, hatLog R |x i - x j| ∂P = ∫⁻ l in Ioc 0 R, ENNReal.ofReal (1 / l ^ 2) *
      ∫⁻ s, (∫⁻ x, ENNReal.ofReal (window (s, s + l) (x i) * window (s, s + l) (x j)) ∂P) := by
  have hm : Measurable fun p : (Fin N → ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (window (p.2.2, p.2.2 + p.2.1) (p.1 i) * window (p.2.2, p.2.2 + p.2.1) (p.1 j)) := by
    have h1 : ∀ i : Fin N, Measurable fun p : (Fin N → ℝ) × (ℝ × ℝ) => p.1 i := fun i =>
      (measurable_pi_apply i).comp measurable_fst
    have h2 : Measurable fun p : (Fin N → ℝ) × (ℝ × ℝ) => p.2.2 := by fun_prop
    have h3 : Measurable fun p : (Fin N → ℝ) × (ℝ × ℝ) => p.2.2 + p.2.1 := by fun_prop
    exact ((measurable_window_comp h2 h3 (h1 i)).mul (measurable_window_comp h2 h3 (h1 j))).ennreal_ofReal
  unfold hatLog
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun l => ?_
    have h1 : Measurable fun p : (Fin N → ℝ) × ℝ =>
        ENNReal.ofReal (window (p.2, p.2 + l) (p.1 i) * window (p.2, p.2 + l) (p.1 j)) :=
      hm.comp (by fun_prop : Measurable fun p : (Fin N → ℝ) × ℝ => (p.1, (l, p.2)))
    simp only [← lintegral_window]
    rw [lintegral_const_mul _ h1.lintegral_prod_right', lintegral_lintegral_swap h1.aemeasurable]
  · have h1 : Measurable fun p : (Fin N → ℝ) × ℝ => ENNReal.ofReal (1 / p.2 ^ 2) := by fun_prop
    have h2 : Measurable fun p : (Fin N → ℝ) × ℝ => ENNReal.ofReal (p.2 - |p.1 i - p.1 j|) := by
      fun_prop
    exact (h1.mul h2).aemeasurable

theorem measurable_window_expect (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P] (i j : Fin N) :
    Measurable fun p : ℝ × ℝ => ∫⁻ x, ENNReal.ofReal
      (window (p.2, p.2 + p.1) (x i) * window (p.2, p.2 + p.1) (x j)) ∂P := by
  have h1 : ∀ i : Fin N, Measurable fun p : (ℝ × ℝ) × (Fin N → ℝ) => p.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have h2 : Measurable fun p : (ℝ × ℝ) × (Fin N → ℝ) => p.1.2 := by fun_prop
  have h3 : Measurable fun p : (ℝ × ℝ) × (Fin N → ℝ) => p.1.2 + p.1.1 := by fun_prop
  have hm : Measurable fun p : (ℝ × ℝ) × (Fin N → ℝ) =>
      ENNReal.ofReal (window (p.1.2, p.1.2 + p.1.1) (p.2 i) *
        window (p.1.2, p.1.2 + p.1.1) (p.2 j)) :=
    ((measurable_window_comp h2 h3 (h1 i)).mul (measurable_window_comp h2 h3 (h1 j))).ennreal_ofReal
  exact hm.lintegral_prod_right'

theorem sum_lintegral_hatLog (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P] (R : ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, hatLog R |x i - x j| ∂P =
      ∫⁻ l in Ioc 0 R, ENNReal.ofReal (1 / l ^ 2) * ∫⁻ s, ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∫⁻ x, ENNReal.ofReal (window (s, s + l) (x i) * window (s, s + l) (x j)) ∂P := by
  set G : Fin N → Fin N → ℝ × ℝ → ℝ≥0∞ := fun i j p => ∫⁻ x, ENNReal.ofReal
      (window (p.2, p.2 + p.1) (x i) * window (p.2, p.2 + p.1) (x j)) ∂P with hG
  have hGm : ∀ i j, Measurable (G i j) := measurable_window_expect P
  have h0 : ∀ i j, ∫⁻ x, hatLog R |x i - x j| ∂P =
      ∫⁻ l in Ioc 0 R, ENNReal.ofReal (1 / l ^ 2) * ∫⁻ s, G i j (l, s) := lintegral_hatLog P R
  have h3 : Measurable fun l : ℝ => ENNReal.ofReal (1 / l ^ 2) := by fun_prop
  have h1 : ∀ i j, Measurable fun l : ℝ => ENNReal.ofReal (1 / l ^ 2) * ∫⁻ s, G i j (l, s) :=
    fun i j => h3.mul (hGm i j).lintegral_prod_right'
  have h2 : ∀ (l : ℝ) i j, Measurable fun s : ℝ => G i j (l, s) := fun l i j =>
    (hGm i j).comp (by fun_prop : Measurable fun s : ℝ => (l, s))
  have h4 : ∀ (l s : ℝ) i j, ∫⁻ x, ENNReal.ofReal
      (window (s, s + l) (x i) * window (s, s + l) (x j)) ∂P = G i j (l, s) := fun l s i j => rfl
  simp only [h0, h4]
  clear_value G
  rw [Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ fun j _ => h1 i j).symm,
    ← lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => h1 i j]
  refine lintegral_congr fun l => ?_
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => h2 l i j,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => h2 l i j, Finset.mul_sum]

/-- The truncated energy is smallest for the law with the most regular window counts. -/
theorem hat_energy_le {P Q : Measure (Fin N → ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hP : ∑ i, P.map (fun x => x i) = ν)
    (hQ : ∑ i, Q.map (fun x => x i) = ν)
    (hq : ∀ z : ℝ × ℝ, z.1 ≤ z.2 → ∃ q : ℤ,
      ∀ᵐ x ∂Q, (∑ i, window z (x i) - q) * (∑ i, window z (x i) - q - 1) = 0) (R : ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, hatLog R |x i - x j| ∂Q ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, hatLog R |x i - x j| ∂P := by
  rw [sum_lintegral_hatLog, sum_lintegral_hatLog]
  refine setLIntegral_mono' measurableSet_Ioc fun l hl => mul_le_mul_right (lintegral_mono fun s => ?_) _
  obtain ⟨q, hq'⟩ := hq (s, s + l) (by simp only; linarith [hl.1])
  exact window_pairs_le hP hQ _ q hq'

/-! ### The limit `R → ∞` -/

theorem measurable_hatLog (R : ℝ) : Measurable (hatLog R) := by
  refine Antitone.measurable fun a b hab => lintegral_mono fun l => ?_
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith)) _

theorem log_one_add_abs_sub_le (a b : ℝ) :
    log (1 + |a - b|) ≤ log (1 + |a|) + log (1 + |b|) := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  rw [← log_mul (by positivity) (by positivity)]
  refine log_le_log (by positivity) ?_
  nlinarith [abs_sub a b, mul_nonneg ha hb]

/-- The sum of `hatError` over the pairs. -/
noncomputable def errorSum (R : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, hatError R |x i - x j|

theorem measurable_errorSum (R : ℝ) : Measurable (errorSum (N := N) R) :=
  Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (measurable_hatError R).comp (by fun_prop : Measurable fun x : Fin N → ℝ => |x i - x j|)

/-- The bound of `errorSum`. -/
noncomputable def errorBound (x : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (1 + (log (1 + |x i|) + log (1 + |x j|)))

theorem errorSum_mem {R : ℝ} (hR : 1 ≤ R) {x : Fin N → ℝ} (hx : ∀ i j, i ≠ j → x i ≠ x j) :
    0 ≤ errorSum R x ∧ errorSum R x ≤ errorBound x := by
  have h : ∀ i, ∀ j ∈ Finset.univ.erase i, 0 < |x i - x j| := fun i j hj =>
    abs_pos.2 (sub_ne_zero.2 (hx i j (Finset.ne_of_mem_erase hj).symm))
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => (hatError_mem hR (h i j hj)).1,
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      (hatError_mem hR (h i j hj)).2.trans ?_⟩
  have := log_one_add_abs_sub_le (x i) (x j)
  linarith

theorem sum_hatReal (R : ℝ) (x : Fin N → ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, hatReal R |x i - x j| =
      ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| + errorSum R x +
        ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (log R - 1) := by
  rw [errorSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hatError]
  ring

theorem sum_lintegral_hatLog_eq (P : Measure (Fin N → ℝ)) (R : ℝ)
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, hatLog R |x i - x j| ∂P =
      ∫⁻ x, ENNReal.ofReal (∑ i, ∑ j ∈ Finset.univ.erase i, hatReal R |x i - x j|) ∂P := by
  have hm : ∀ i j, Measurable fun x : Fin N → ℝ => hatLog R |x i - x j| := fun i j =>
    (measurable_hatLog R).comp (by fun_prop : Measurable fun x : Fin N → ℝ => |x i - x j|)
  rw [Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ fun j _ => hm i j).symm,
    ← lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hm i j]
  refine lintegral_congr_ae ?_
  filter_upwards [hne] with x hx
  have h : ∀ i, ∀ j ∈ Finset.univ.erase i, 0 < |x i - x j| := fun i j hj =>
    abs_pos.2 (sub_ne_zero.2 (hx i j (Finset.ne_of_mem_erase hj).symm))
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j hj => hatReal_nonneg (h i j hj)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j hj => hatReal_nonneg (h i j hj)]
  exact Finset.sum_congr rfl fun j hj => hatLog_eq (h i j hj)

theorem integrable_errorBound {P : Measure (Fin N → ℝ)} [IsProbabilityMeasure P] {ν : Measure ℝ}
    (hP : ∑ i, P.map (fun x => x i) = ν) (hmom : Integrable (fun x => log (1 + |x|)) ν) :
    Integrable (errorBound (N := N)) P := by
  have h := (sum_integral_marginal hP (g := fun x => log (1 + |x|)) (by fun_prop) hmom).1
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_const _).add ((h i).add (h j))

theorem integrable_errorSum {P : Measure (Fin N → ℝ)} [IsProbabilityMeasure P] {ν : Measure ℝ}
    (hP : ∑ i, P.map (fun x => x i) = ν) (hmom : Integrable (fun x => log (1 + |x|)) ν)
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j) {R : ℝ} (hR : 1 ≤ R) :
    Integrable (errorSum (N := N) R) P := by
  refine (integrable_errorBound hP hmom).mono' (measurable_errorSum R).aestronglyMeasurable ?_
  filter_upwards [hne] with x hx
  rw [norm_of_nonneg (errorSum_mem hR hx).1]
  exact (errorSum_mem hR hx).2

/-- If the window counts of `Q` take only two consecutive values, then `Q` has the smallest
logarithmic energy among the laws with the same one-particle measure. -/
theorem line_energy_le_of_regular {P Q : Measure (Fin N → ℝ)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hmom : Integrable (fun x => log (1 + |x|)) ν) (hP : ∑ i, P.map (fun x => x i) = ν)
    (hQ : ∑ i, Q.map (fun x => x i) = ν)
    (hq : ∀ z : ℝ × ℝ, z.1 ≤ z.2 → ∃ q : ℤ,
      ∀ᵐ x ∂Q, (∑ i, window z (x i) - q) * (∑ i, window z (x i) - q - 1) = 0)
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j)
    (hint : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j|) P) :
    (∀ᵐ x ∂Q, ∀ i j, i ≠ j → x i ≠ x j) ∧
    Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j|) Q ∧
    ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| ∂Q ≤
      ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| ∂P := by
  set S : (Fin N → ℝ) → ℝ := fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| with hS
  set H : ℝ → (Fin N → ℝ) → ℝ := fun R x =>
    ∑ i, ∑ j ∈ Finset.univ.erase i, hatReal R |x i - x j| with hH
  set c : ℝ → ℝ := fun R => ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (log R - 1) with hc
  have hHS : ∀ R, H R = fun x => S x + errorSum R x + c R := fun R => funext (sum_hatReal R)
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => by fun_prop
  have hHm : ∀ R, Measurable (H R) := fun R => by
    rw [hHS]
    exact (hSm.add (measurable_errorSum R)).add measurable_const
  have hH0 : ∀ R x, (∀ i j, i ≠ j → x i ≠ x j) → 0 ≤ H R x := fun R x hx =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      hatReal_nonneg (abs_pos.2 (sub_ne_zero.2 (hx i j (Finset.ne_of_mem_erase hj).symm)))
  -- the law `P`
  have hPi : ∀ R, 1 ≤ R → Integrable (H R) P := fun R hR => by
    rw [hHS]
    exact (hint.add (integrable_errorSum hP hmom hne hR)).add (integrable_const _)
  have hPe : ∀ R, 1 ≤ R → ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, hatLog R |x i - x j| ∂P =
      ENNReal.ofReal (∫ x, H R x ∂P) := fun R hR => by
    rw [sum_lintegral_hatLog_eq P R hne]
    exact (ofReal_integral_eq_lintegral_ofReal (hPi R hR) (hne.mono fun x hx => hH0 R x hx)).symm
  have hQP := fun R => hat_energy_le hP hQ hq R
  -- the law `Q`
  have hneQ : ∀ᵐ x ∂Q, ∀ i j, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun x h => absurd hij h
    have h1 : ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, hatLog 1 |x i - x j| ∂Q < ⊤ :=
      ((hQP 1).trans_eq (hPe 1 le_rfl)).trans_lt ENNReal.ofReal_lt_top
    have h2 := (ENNReal.sum_lt_top.1 ((ENNReal.sum_lt_top.1 h1) i (Finset.mem_univ i))) j
      (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)
    have hm : Measurable fun x : Fin N → ℝ => hatLog 1 |x i - x j| :=
      (measurable_hatLog 1).comp (by fun_prop : Measurable fun x : Fin N → ℝ => |x i - x j|)
    filter_upwards [ae_lt_top hm h2.ne] with x hx _ h
    rw [h, sub_self, abs_zero, hatLog_zero one_pos] at hx
    exact lt_irrefl _ hx
  have hQl : ∀ R, 1 ≤ R → ∫⁻ x, ENNReal.ofReal (H R x) ∂Q ≤ ENNReal.ofReal (∫ x, H R x ∂P) :=
    fun R hR => by
      rw [← hPe R hR]
      refine le_trans (le_of_eq ?_) (hQP R)
      exact (sum_lintegral_hatLog_eq Q R hneQ).symm
  have hQi : ∀ R, 1 ≤ R → Integrable (H R) Q := fun R hR => by
    refine ⟨(hHm R).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hneQ.mono fun x hx => hH0 R x hx)]
    exact (hQl R hR).trans_lt ENNReal.ofReal_lt_top
  have hSQ : Integrable S Q := by
    refine (((hQi 1 le_rfl).sub (integrable_errorSum hQ hmom hneQ le_rfl)).sub
      (integrable_const (c 1))).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hHS]
    ring
  refine ⟨hneQ, hSQ, ?_⟩
  have hI : ∀ (μ : Measure (Fin N → ℝ)) [IsProbabilityMeasure μ], Integrable S μ → ∀ R,
      Integrable (errorSum (N := N) R) μ →
      ∫ x, H R x ∂μ = ∫ x, S x ∂μ + ∫ x, errorSum R x ∂μ + c R := fun μ _ h1 R h2 => by
    rw [hHS, MeasureTheory.integral_add (f := fun x => S x + errorSum R x) (h1.add h2)
      (integrable_const _), MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const, probReal_univ, one_smul]
  have key : ∀ R, 1 ≤ R → ∫ x, S x ∂Q ≤ ∫ x, S x ∂P + ∫ x, errorSum R x ∂P := fun R hR => by
    have h1 : ∫ x, H R x ∂Q ≤ ∫ x, H R x ∂P := by
      rw [integral_eq_lintegral_of_nonneg_ae (hneQ.mono fun x hx => hH0 R x hx)
        (hHm R).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal
        (integral_nonneg_of_ae (hne.mono fun x hx => hH0 R x hx)) (hQl R hR)
    rw [hI Q hSQ R (integrable_errorSum hQ hmom hneQ hR),
      hI P hint R (integrable_errorSum hP hmom hne hR)] at h1
    have h2 : 0 ≤ ∫ x, errorSum R x ∂Q :=
      integral_nonneg_of_ae (hneQ.mono fun x hx => (errorSum_mem hR hx).1)
    linarith
  have hlim : Tendsto (fun R => ∫ x, errorSum R x ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := atTop)
      (F := fun R => errorSum (N := N) R) (f := fun _ => 0) errorBound
      (Eventually.of_forall fun R => (measurable_errorSum R).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop 1] with R hR
        filter_upwards [hne] with x hx
        rw [norm_of_nonneg (errorSum_mem hR hx).1]
        exact (errorSum_mem hR hx).2)
      (integrable_errorBound hP hmom) (by
        refine Eventually.of_forall fun x => ?_
        have h2 : Tendsto (fun R => errorSum R x) atTop
            (𝓝 (∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (0 : ℝ))) :=
          tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => tendsto_hatError
        simpa using h2)
    simpa using h1
  have h3 := (tendsto_const_nhds (x := ∫ x, S x ∂P)).add hlim
  rw [add_zero] at h3
  exact ge_of_tendsto h3 ((eventually_ge_atTop 1).mono key)

/-! ### The comonotone law -/

/-- The quantile function of a finite measure. -/
theorem exists_quantile (hN : 0 < N) (ν : Measure ℝ) (hν : ν univ = N) :
    ∃ X : ℝ → ℝ, Measurable X ∧ ∀ p ∈ Ioo (0 : ℝ) N, ∀ x, X p ≤ x ↔ p ≤ ν.real (Iic x) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNe : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.natCast_lt_top N⟩
  set μ : Measure ℝ := (N : ℝ≥0∞)⁻¹ • ν with hμ
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [hμ, _root_.smul_apply, hν, smul_eq_mul, ENNReal.inv_mul_cancel hNe (ENNReal.natCast_ne_top N)]⟩
  set F : ℝ → ℝ := fun x => ν.real (Iic x) with hF
  have hFμ : ∀ x, F x = N * ProbabilityTheory.cdf μ x := fun x => by
    rw [ProbabilityTheory.cdf_eq_real, hμ, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, mul_inv_cancel_left₀ hN'.ne']
  have hmono : Monotone F := fun x y hxy => measureReal_mono (Iic_subset_Iic.2 hxy)
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h := (ProbabilityTheory.tendsto_cdf_atBot μ).const_mul (N : ℝ)
    rw [mul_zero] at h
    exact h.congr fun x => (hFμ x).symm
  have htop : Tendsto F atTop (𝓝 N) := by
    have h := (ProbabilityTheory.tendsto_cdf_atTop μ).const_mul (N : ℝ)
    rw [mul_one] at h
    exact h.congr fun x => (hFμ x).symm
  have hright : ∀ x, Tendsto F (𝓝[>] x) (𝓝 (F x)) := fun x => by
    have h1 : Tendsto (ProbabilityTheory.cdf μ) (𝓝[>] x) (𝓝 (ProbabilityTheory.cdf μ x)) :=
      ((ProbabilityTheory.cdf μ).right_continuous x).mono_left (nhdsWithin_mono x Ioi_subset_Ici_self)
    have h := h1.const_mul (N : ℝ)
    rw [← hFμ] at h
    exact h.congr fun x => (hFμ x).symm
  have key : ∀ p ∈ Ioo (0 : ℝ) N, ∀ x, sInf {x | p ≤ F x} ≤ x ↔ p ≤ F x := fun p hp x => by
    obtain ⟨b, hb⟩ := (hbot.eventually (gt_mem_nhds hp.1)).exists
    obtain ⟨t, ht⟩ := (htop.eventually (lt_mem_nhds hp.2)).exists
    have hbdd : BddBelow {x | p ≤ F x} := ⟨b, fun y hy => le_of_not_gt fun h =>
      absurd (hy.trans (hmono h.le)) (not_le.2 hb)⟩
    refine ⟨fun h => ?_, fun h => csInf_le hbdd h⟩
    refine le_trans ?_ (hmono h)
    refine ge_of_tendsto (hright _) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt ⟨t, ht.le⟩ hy
    exact le_trans hs (hmono hsy.le)
  classical
  refine ⟨fun p => if p ∈ Ioo (0 : ℝ) N then sInf {x | p ≤ F x} else 0, measurable_of_Iic fun x => ?_,
    fun p hp x => ?_⟩
  · have h : (fun p => if p ∈ Ioo (0 : ℝ) N then sInf {x | p ≤ F x} else 0) ⁻¹' Iic x =
        Ioo (0 : ℝ) N ∩ Iic (F x) ∪ (Ioo (0 : ℝ) N)ᶜ ∩ {_p | 0 ≤ x} := by
      ext p
      by_cases hp : p ∈ Ioo (0 : ℝ) N
      · have h1 : (if p ∈ Ioo (0 : ℝ) N then sInf {x | p ≤ F x} else 0) ≤ x ↔ p ≤ F x := by
          rw [ite_eq_left hp]
          exact key p hp x
        exact h1.trans ⟨fun h => Or.inl ⟨hp, h⟩, fun h => h.elim (fun h => h.2) fun h => absurd hp h.1⟩
      · have h1 : (if p ∈ Ioo (0 : ℝ) N then sInf {x | p ≤ F x} else 0) ≤ x ↔ 0 ≤ x := by
          rw [ite_eq_right hp]
        exact h1.trans ⟨fun h => Or.inr ⟨hp, h⟩, fun h => h.elim (fun h => absurd h.1 hp) fun h => h.2⟩
    rw [h]
    exact (measurableSet_Ioo.inter measurableSet_Iic).union
      (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
  · simp only [ite_eq_left hp]
    exact key p hp x

/-- The comonotone law: the points `X τ, X (τ + 1), ..., X (τ + N - 1)`, with `τ` uniform. -/
noncomputable def comonotoneLaw (N : ℕ) (X : ℝ → ℝ) : Measure (Fin N → ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) 1)).map fun t i => X (t + i)

theorem measurable_comonotone {X : ℝ → ℝ} (hX : Measurable X) :
    Measurable fun (t : ℝ) (i : Fin N) => X (t + i) :=
  measurable_pi_iff.2 fun _ => hX.comp (measurable_id.add_const _)

theorem comonotone_marginal {ν : Measure ℝ} (hν : ν univ = N) {X : ℝ → ℝ} (hXm : Measurable X)
    (hX : ∀ p ∈ Ioo (0 : ℝ) N, ∀ x, X p ≤ x ↔ p ≤ ν.real (Iic x)) :
    ∑ i, (comonotoneLaw N X).map (fun x => x i) = ν := by
  have hfin : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.natCast_lt_top N⟩
  have hprob : IsProbabilityMeasure (comonotoneLaw N X) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_comonotone hXm).aemeasurable).2 inferInstance
  have hfin2 : IsFiniteMeasure (∑ i, (comonotoneLaw N X).map (fun x => x i)) := inferInstance
  refine Measure.ext_of_Iic _ _ fun a => ?_
  have h1 : ∀ i : Fin N, ((comonotoneLaw N X).map (fun x => x i)) (Iic a) =
      ∫⁻ t in Ioc (0 : ℝ) 1, (X ⁻¹' Iic a).indicator 1 (t + i) := fun i => by
    rw [comonotoneLaw, Measure.map_map (measurable_pi_apply i) (measurable_comonotone hXm),
      Measure.map_apply ((measurable_pi_apply i).comp (measurable_comonotone hXm)) measurableSet_Iic,
      ← lintegral_indicator_one (((measurable_pi_apply i).comp (measurable_comonotone hXm))
        measurableSet_Iic)]
    rfl
  have hFN : ν.real (Iic a) ≤ N := by
    have h2 : ν.real (Iic a) ≤ ν.real univ := measureReal_mono (subset_univ _)
    rwa [measureReal_def ν univ, hν, ENNReal.toReal_natCast] at h2
  rw [_root_.sum_apply, Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    ∫⁻ t in Ioc (0 : ℝ) 1, (X ⁻¹' Iic a).indicator (1 : ℝ → ℝ≥0∞) (t + i)) N, sum_lintegral_shift]
  have h3 : ∫⁻ p in Ioc (0 : ℝ) N, (X ⁻¹' Iic a).indicator (1 : ℝ → ℝ≥0∞) p =
      ∫⁻ p in Ioc (0 : ℝ) N, (Iic (ν.real (Iic a))).indicator (1 : ℝ → ℝ≥0∞) p := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume (N : ℝ))]
      with p hp hp'
    have h4 := hX p ⟨hp.1, lt_of_le_of_ne hp.2 hp'⟩ a
    by_cases h5 : X p ≤ a
    · rw [indicator_of_mem (show p ∈ X ⁻¹' Iic a from h5), indicator_of_mem (h4.1 h5)]
    · rw [indicator_of_notMem (show p ∉ X ⁻¹' Iic a from h5),
        indicator_of_notMem (fun h => h5 (h4.2 h))]
  rw [h3, lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    show Iic (ν.real (Iic a)) ∩ Ioc (0 : ℝ) N = Ioc 0 (ν.real (Iic a)) from ?_, Real.volume_Ioc,
    sub_zero, ofReal_measureReal]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hFN⟩⟩

/-- For the comonotone law the number of points in a window takes only two values. -/
theorem comonotone_window {ν : Measure ℝ} (hν : ν univ = N) {X : ℝ → ℝ} (hXm : Measurable X)
    (hX : ∀ p ∈ Ioo (0 : ℝ) N, ∀ x, X p ≤ x ↔ p ≤ ν.real (Iic x)) {z : ℝ × ℝ} (hz : z.1 ≤ z.2) :
    ∃ q : ℤ, ∀ᵐ x ∂comonotoneLaw N X,
      (∑ i, window z (x i) - q) * (∑ i, window z (x i) - q - 1) = 0 := by
  have hfin : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.natCast_lt_top N⟩
  set F : ℝ → ℝ := fun x => ν.real (Iic x) with hF
  have hFN : F z.2 ≤ N := by
    have h2 : ν.real (Iic z.2) ≤ ν.real univ := measureReal_mono (subset_univ _)
    rwa [measureReal_def ν univ, hν, ENNReal.toReal_natCast] at h2
  have hFm : F z.1 ≤ F z.2 := measureReal_mono (Iic_subset_Iic.2 hz)
  refine ⟨⌊F z.2 - F z.1⌋, ?_⟩
  have hm : Measurable fun x : Fin N → ℝ => ∑ i, window z (x i) :=
    Finset.measurable_fun_sum _ fun i _ => (measurable_window_right z).comp (measurable_pi_apply i)
  refine (ae_map_iff (measurable_comonotone hXm).aemeasurable
    (measurableSet_eq_fun ((hm.sub_const _).mul ((hm.sub_const _).sub_const _)) measurable_const)).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))]
    with t ht ht'
  have hmem : ∀ i : Fin N, t + i ∈ Ioo (0 : ℝ) N := fun i => by
    have h1 : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h3 := lt_of_le_of_ne ht.2 ht'
    exact ⟨by linarith [ht.1], by linarith⟩
  have h1 : ∑ i : Fin N, window z (X (t + i)) = ((Finset.univ.filter fun i : Fin N =>
      F z.1 < t + i ∧ t + i ≤ F z.2).card : ℝ) := by
    have h2 : ∀ i : Fin N, (z.1 < X (t + i) ∧ X (t + i) ≤ z.2) ↔ (F z.1 < t + i ∧ t + i ≤ F z.2) :=
      fun i => by rw [← not_le, hX _ (hmem i), hX _ (hmem i), not_le]
    simp only [window, h2]
    simp
  have h3 := card_shifts (measureReal_nonneg : 0 ≤ F z.1) hFN hFm ht
  have h4 : ((Finset.univ.filter fun i : Fin N => F z.1 < t + i ∧ t + i ≤ F z.2).card : ℝ) =
      ((⌊F z.2 - t⌋ - ⌊F z.1 - t⌋ : ℤ) : ℝ) := by
    rw [← h3]
    push_cast
    rfl
  change (∑ i : Fin N, window z (X (t + i)) - (⌊F z.2 - F z.1⌋ : ℝ)) *
    (∑ i : Fin N, window z (X (t + i)) - (⌊F z.2 - F z.1⌋ : ℝ) - 1) = 0
  rw [h1, h4]
  exact_mod_cast floor_sub_floor (F z.1) (F z.2) t

/-- **Any law costs at least as much as the comonotone law, for `-log |x|` on the line.**  Let `ν` be
any measure on `ℝ` of mass `N ≥ 1` with `∫ log (1 + |x|) dν < ∞` (no density is assumed), and let `X`
be its quantile function on `(0, N)`.  Let `P` be a law of `N` almost surely distinct points with
one-particle measure `ν` and finite energy.  Then the points `X τ, X (τ + 1), ..., X (τ + N - 1)`, `τ`
uniform in `(0, 1]`, have the one-particle measure `ν`, are almost surely distinct, have finite
energy, and their energy is at most the energy of `P`. -/
theorem comonotone_le_energy_line {ν : Measure ℝ} (hν : ν univ = N)
    (hmom : Integrable (fun x => log (1 + |x|)) ν) {X : ℝ → ℝ} (hXm : Measurable X)
    (hX : ∀ p ∈ Ioo (0 : ℝ) N, ∀ x, X p ≤ x ↔ p ≤ ν.real (Iic x))
    (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P] (hP : ∑ i, P.map (fun x => x i) = ν)
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j)
    (hint : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j|) P) :
    ∑ i, (comonotoneLaw N X).map (fun x => x i) = ν ∧
    (∀ᵐ x ∂comonotoneLaw N X, ∀ i j, i ≠ j → x i ≠ x j) ∧
    Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j|) (comonotoneLaw N X) ∧
    ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| ∂comonotoneLaw N X =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, -log |X (t + i) - X (t + j)| ∧
    ∫ t in (0 : ℝ)..1, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, -log |X (t + i) - X (t + j)| ≤
      ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| ∂P := by
  have hfin : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.natCast_lt_top N⟩
  have hprob : IsProbabilityMeasure (comonotoneLaw N X) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_comonotone hXm).aemeasurable).2 inferInstance
  have hQ := comonotone_marginal hν hXm hX
  obtain ⟨h1, h2, h3⟩ := line_energy_le_of_regular hmom hP hQ
    (fun z hz => comonotone_window hν hXm hX hz) hne hint
  have hSm : Measurable fun x : Fin N → ℝ => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => by fun_prop
  have h4 : ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| ∂comonotoneLaw N X =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, -log |X (t + i) - X (t + j)| := by
    rw [comonotoneLaw, integral_map (measurable_comonotone hXm).aemeasurable
      hSm.aestronglyMeasurable, intervalIntegral.integral_of_le zero_le_one]
  exact ⟨hQ, h1, h2, h4, h4 ▸ h3⟩

end LogGas

#print axioms LogGas.exists_quantile
#print axioms LogGas.comonotone_le_energy_line
