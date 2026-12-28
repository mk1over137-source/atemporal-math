import LogGas.Line

/-!
# The constant in Theorem L is sharp

Equality holds for every `N ≥ 1` for equally spaced points on the circle with a uniform random
angle.
-/

open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped ENNReal

namespace LogGas

variable {N : ℕ}

/-! ### The energy of equally spaced points -/

theorem sum_chordLog_lattice (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, chordLog (2 * π * i / N - 2 * π * j / N) = log N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.pos; omega⟩
  set z : ℂ := Complex.exp (2 * π * Complex.I / (n + 1 : ℕ)) with hz
  have hp : IsPrimitiveRoot z (n + 1) := Complex.isPrimitiveRoot_exp _ n.succ_ne_zero
  have hexp : ∀ k : ℕ, Complex.exp ((2 * π * k / (n + 1 : ℕ) : ℝ) * Complex.I) = z ^ k := fun k => by
    rw [hz, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hnorm : ‖z‖ = 1 := hp.norm'_eq_one n.succ_ne_zero
  have hadd : ∀ a b : Fin (n + 1), z ^ ((a + b : Fin (n + 1)) : ℕ) = z ^ (a : ℕ) * z ^ (b : ℕ) :=
    fun a b => by rw [Fin.val_add, ← pow_eq_pow_mod _ hp.pow_eq_one, pow_add]
  have h1 : ∀ k : Fin (n + 1), chordLog (2 * π * i / (n + 1 : ℕ) - 2 * π * (i + k : Fin (n + 1)) /
      (n + 1 : ℕ)) = log ‖1 - z ^ (k : ℕ)‖ := fun k => by
    rw [chordLog_eq_log_norm, hexp, hexp, hadd, ← mul_one_sub, norm_mul, norm_pow, hnorm, one_pow,
      one_mul]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), ← Equiv.sum_comp (Equiv.addLeft i)]
  simp only [Equiv.coe_addLeft, h1]
  have h2 := h1 0
  rw [add_zero] at h2
  rw [h2, Fin.sum_univ_succ, add_sub_cancel_left]
  have h3 : ∀ k : Fin n, ‖1 - z ^ ((k.succ : Fin (n + 1)) : ℕ)‖ ≠ 0 := fun k => by
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact (hp.pow_ne_one_of_pos_of_lt (by simp) k.succ.isLt).symm
  rw [← log_prod fun k _ => h3 k, ← norm_prod]
  simp only [Fin.val_succ]
  rw [Fin.prod_univ_eq_prod_range (fun k => 1 - z ^ (k + 1)) n, hp.prod_one_sub_pow_eq_order]
  norm_cast

theorem integral_chordLog : ∫ t in (0 : ℝ)..2 * π, chordLog t = 0 := by
  have h1 : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) (2 * π) → chordLog t = log 2 + log (sin (t / 2)) := by
    filter_upwards [ae_sin_ne_zero 0] with t ht _
    rw [zero_sub, neg_div, sin_neg, neg_ne_zero] at ht
    exact log_mul two_ne_zero ht
  have h2 : IntervalIntegrable (fun t => log (sin (t / 2))) volume 0 (2 * π) := by
    refine ((intervalIntegrable_chordLog 0 (2 * π)).sub
      (intervalIntegrable_const (c := log 2))).congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).2 h1] with t ht
    simp only [ht, add_sub_cancel_left]
  rw [intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_add intervalIntegrable_const h2,
    intervalIntegral.integral_const, intervalIntegral.integral_comp_div (fun t => log (sin t))
      two_ne_zero, zero_div, mul_div_cancel_left₀ _ two_ne_zero, integral_log_sin_zero_pi]
  simp only [smul_eq_mul]
  ring

theorem integral_chordLog_sub (x : ℝ) : ∫ y in (0 : ℝ)..2 * π, chordLog (x - y) = 0 := by
  have hper : Function.Periodic chordLog (2 * π) := chordLog_add_two_pi
  rw [intervalIntegral.integral_comp_sub_left]
  have h := hper.intervalIntegral_add_eq (x - 2 * π) 0
  rw [sub_add_cancel, zero_add, integral_chordLog] at h
  rw [sub_zero, h]

/-! ### The law of equally spaced points -/

theorem sum_lintegral_shift (g : ℝ → ℝ≥0∞) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∫⁻ t in Ioc (0 : ℝ) 1, g (t + i) = ∫⁻ p in Ioc (0 : ℝ) n, g p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Ioc (0 : ℝ) (n + 1 : ℕ) = Ioc 0 (n : ℝ) ∪ Ioc (n : ℝ) (n + 1) := by
      rw [Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg n) (by linarith)]
      push_cast
      rfl
    have h2 := (measurePreserving_add_right (volume : Measure ℝ) n).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight (n : ℝ)).measurableEmbedding g (Ioc (n : ℝ) (n + 1))
    have h3 : (fun x : ℝ => x + n) ⁻¹' Ioc (n : ℝ) (n + 1) = Ioc 0 1 := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_preimage]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [h3] at h2
    rw [Finset.sum_range_succ, ih, h2, h1, lintegral_union measurableSet_Ioc]
    exact Ioc_disjoint_Ioc_of_le le_rfl

/-- Equally spaced points in `(0, 2π]`. -/
noncomputable def latticePoint (N : ℕ) (t : ℝ) (i : Fin N) : ℝ := 2 * π / N * (t + i)

/-- The law of equally spaced points with a uniform random angle. -/
noncomputable def latticeLaw (N : ℕ) : Measure (Fin N → ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) 1)).map (latticePoint N)

theorem measurable_latticePoint : Measurable (latticePoint N) :=
  measurable_pi_iff.2 fun i => by
    unfold latticePoint
    fun_prop

instance : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩

instance : IsProbabilityMeasure (latticeLaw N) :=
  (Measure.isProbabilityMeasure_map_iff measurable_latticePoint.aemeasurable).2 inferInstance

theorem latticePoint_ne (t : ℝ) {i j : Fin N} (h : i ≠ j) : latticePoint N t i ≠ latticePoint N t j := by
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  unfold latticePoint
  intro h1
  have h2 := mul_left_cancel₀ (div_pos two_pi_pos hN).ne' h1
  exact h (Fin.ext (by exact_mod_cast add_left_cancel h2))

theorem lattice_energy (t : ℝ) : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
    chordLog (latticePoint N t i - latticePoint N t j) = N * log N := by
  have h1 : ∀ i j : Fin N, latticePoint N t i - latticePoint N t j =
      2 * π * i / N - 2 * π * j / N := fun i j => by
    unfold latticePoint
    ring
  simp only [h1, sum_chordLog_lattice, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem sum_lintegral_lattice (hN : 0 < N) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∑ i, ∫⁻ x, g (x i) ∂latticeLaw N =
      ∫⁻ x in Ioc 0 (2 * π), ENNReal.ofReal (N / (2 * π)) * g x := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < 2 * π / N := div_pos two_pi_pos hN'
  have h1 : ∀ i : Fin N, ∫⁻ x, g (x i) ∂latticeLaw N =
      ∫⁻ t in Ioc (0 : ℝ) 1, (fun p => g (2 * π / N * p)) (t + i) := fun i => by
    have h2 : Measurable fun x : Fin N → ℝ => g (x i) := hg.comp (measurable_pi_apply i)
    rw [latticeLaw, lintegral_map h2 measurable_latticePoint]
    rfl
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∫⁻ t in Ioc (0 : ℝ) 1, g (2 * π / N * (t + i))) N,
    sum_lintegral_shift (fun p => g (2 * π / N * p))]
  have h3 := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x => N / (2 * π) * x)
    (f' := fun _ => N / (2 * π)) (measurableSet_Ioc (a := 0) (b := 2 * π))
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul ((N : ℝ) / (2 * π))).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ (div_pos hN' two_pi_pos).ne' h)
    (fun p => g (2 * π / N * p))
  have h4 : (fun x => N / (2 * π) * x) '' Ioc 0 (2 * π) = Ioc (0 : ℝ) N := by
    rw [image_mul_left_Ioc (div_pos hN' two_pi_pos), mul_zero, div_mul_cancel₀ _ two_pi_pos.ne']
  rw [h4] at h3
  rw [h3]
  refine lintegral_congr fun x => ?_
  have h5 : 2 * π / N * (N / (2 * π) * x) = x := by
    have := two_pi_pos.ne'
    have := hN'.ne'
    field_simp
  simp only [h5, abs_of_pos (div_pos hN' two_pi_pos)]

theorem measure_ext_lintegral {μ ν : Measure ℝ}
    (h : ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂μ = ∫⁻ x, g x ∂ν) : μ = ν := by
  ext s hs
  have := h (s.indicator 1) (measurable_one.indicator hs)
  rwa [lintegral_indicator_one hs, lintegral_indicator_one hs] at this

/-- The one-particle density of the lattice law is uniform. -/
theorem lattice_marginal (hN : 0 < N) : ∑ i, (latticeLaw N).map (fun x => x i) =
    (volume.restrict (Ioc 0 (2 * π))).withDensity fun _ => ENNReal.ofReal (N / (2 * π)) := by
  refine measure_ext_lintegral fun g hg => ?_
  rw [← sum_lintegral_marginal rfl hg, sum_lintegral_lattice hN hg,
    lintegral_withDensity_eq_lintegral_mul _ measurable_const hg]
  rfl

/-- **Theorem L on the circle is sharp for every `N ≥ 1`**: the law of equally spaced points with a
uniform random angle has the constant density `N / (2π)`, satisfies all hypotheses of
`theoremL_circle`, and gives equality. -/
theorem theoremL_circle_sharp (hN : 0 < N) :
    ∑ i, (latticeLaw N).map (fun x => x i) =
      (volume.restrict (Ioc 0 (2 * π))).withDensity (fun _ => ENNReal.ofReal (N / (2 * π))) ∧
    (∀ᵐ x ∂latticeLaw N, ∀ i j, i ≠ j → x i ≠ x j) ∧
    Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      -log |2 * sin ((x i - x j) / 2)|) (latticeLaw N) ∧
    -(∫ _x in (0 : ℝ)..2 * π, N / (2 * π) * log (N / (2 * π))) - N * log (2 * π) =
      ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |2 * sin ((x i - x j) / 2)| ∂latticeLaw N -
      ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        N / (2 * π) * (N / (2 * π)) * -log |2 * sin ((x - y) / 2)| := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := two_pi_pos
  have habs : ∀ t, log |2 * sin (t / 2)| = chordLog t := fun t => by rw [log_abs, chordLog]
  have hm : Measurable fun x : Fin N → ℝ => ∑ i, ∑ j ∈ Finset.univ.erase i,
      -chordLog (x i - x j) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (measurable_chordLog.comp (by fun_prop)).neg
  have hE : ∀ t, ∑ i, ∑ j ∈ Finset.univ.erase i,
      -chordLog (latticePoint N t i - latticePoint N t j) = -(N * log N) := fun t => by
    simp only [Finset.sum_neg_distrib, lattice_energy]
  simp only [habs]
  refine ⟨lattice_marginal hN, ?_, ?_, ?_⟩
  · refine (ae_map_iff measurable_latticePoint.aemeasurable ?_).2
      (Eventually.of_forall fun t i j h => latticePoint_ne t h)
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  · rw [latticeLaw, integrable_map_measure hm.aestronglyMeasurable
      measurable_latticePoint.aemeasurable]
    exact (integrable_const (-(N * log (N : ℝ)))).congr
      (Eventually.of_forall fun t => (hE t).symm)
  · rw [latticeLaw, integral_map measurable_latticePoint.aemeasurable hm.aestronglyMeasurable]
    simp only [hE, mul_neg, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      integral_chordLog_sub, MeasureTheory.integral_const, probReal_univ,
      intervalIntegral.integral_const, smul_eq_mul]
    rw [log_div hN'.ne' hpi.ne']
    field_simp
    ring

end LogGas

#print axioms LogGas.theoremL_circle_sharp
