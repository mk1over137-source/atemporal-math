/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import LogGas.Lintegral

@[expose] public section

/-!
# Theorem L on the circle for an arbitrary density

The law is rotated by a random angle, which leaves the energy unchanged and makes the density
continuous and positive.  The entropy does not increase (Jensen), and the self-energy is lower
semicontinuous (Fatou).
-/

open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped ENNReal

namespace LogGas

variable {N : ℕ}

/-! ### The random angle -/

/-- The law of the random angle: `e σ` with `σ` uniform in `(0, 1]`, with probability `1 - e`, and
uniform on the circle with probability `e`. -/
noncomputable def angleLaw (e : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - e) • (volume.restrict (Ioc (0 : ℝ) 1)).map (fun σ => e * σ) +
    ENNReal.ofReal (e / (2 * π)) • volume.restrict (Ioc 0 (2 * π))

theorem lintegral_angleLaw (e : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂angleLaw e = ENNReal.ofReal (1 - e) * (∫⁻ σ in Ioc (0 : ℝ) 1, f (e * σ)) +
      ENNReal.ofReal (e / (2 * π)) * ∫⁻ s in Ioc 0 (2 * π), f s := by
  rw [angleLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hf (by fun_prop), smul_eq_mul, smul_eq_mul]

theorem isProbabilityMeasure_angleLaw {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (angleLaw e) := by
  refine ⟨?_⟩
  have h := lintegral_angleLaw e (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  rw [h, setLIntegral_one, setLIntegral_one, Real.volume_Ioc, Real.volume_Ioc, sub_zero, sub_zero,
    ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (by have := he.1; positivity),
    div_mul_cancel₀ _ two_pi_pos.ne', ← ENNReal.ofReal_add (by linarith [he.2]) he.1.le]
  simp

section Smooth

variable {f : ℝ → ℝ}

theorem intervalIntegrable_of_periodic (hper : ∀ x, f (x + 2 * π) = f x)
    (hf : IntegrableOn f (Ioc 0 (2 * π))) (a b : ℝ) : IntervalIntegrable f volume a b := by
  have h : Function.Periodic f (2 * π) := hper
  refine h.intervalIntegrable₀ two_pi_pos.ne' ?_ a b
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).2 hf

theorem integrable_angleLaw (hm : Measurable f) (hper : ∀ x, f (x + 2 * π) = f x)
    (hf : IntegrableOn f (Ioc 0 (2 * π))) {e : ℝ} (he : 0 < e) (x : ℝ) :
    Integrable (fun s => f (x - s)) (angleLaw e) := by
  have hi := intervalIntegrable_of_periodic hper hf
  refine Integrable.add_measure (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
    (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
  · have hms : Measurable fun s => f (x - s) := hm.comp (measurable_const.sub measurable_id)
    rw [integrable_map_measure hms.aestronglyMeasurable (measurable_const_mul e).aemeasurable]
    have h1 := ((hi (x - e * 0) (x - e * 1)).comp_sub_left x).comp_mul_left (c := e)
    have h2 : IntervalIntegrable (fun σ => f (x - e * σ)) volume 0 1 := by
      simpa [he.ne'] using h1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h2
  · have h1 := (hi (x - 0) (x - 2 * π)).comp_sub_left x
    have h2 : IntervalIntegrable (fun s => f (x - s)) volume 0 (2 * π) := by simpa using h1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1 h2

/-- The density after the random rotation. -/
noncomputable def smear (e : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s, f (x - s) ∂angleLaw e

theorem smear_eq (hm : Measurable f) (hper : ∀ x, f (x + 2 * π) = f x)
    (hf : IntegrableOn f (Ioc 0 (2 * π))) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    smear e f x = (1 - e) * (e⁻¹ * ∫ t in (x - e)..x, f t) +
      e / (2 * π) * ∫ t in (0 : ℝ)..2 * π, f t := by
  have hi := integrable_angleLaw hm hper hf he.1 x
  have hperf : Function.Periodic f (2 * π) := hper
  rw [angleLaw, integrable_add_measure] at hi
  have hms : Measurable fun s => f (x - s) := hm.comp (measurable_const.sub measurable_id)
  rw [smear, angleLaw, integral_add_measure hi.1 hi.2, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_smul_measure, integral_map (measurable_const_mul e).aemeasurable
      hms.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith [he.2]),
    ENNReal.toReal_ofReal (by have := he.1; positivity), smul_eq_mul, smul_eq_mul,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le two_pi_pos.le,
    intervalIntegral.integral_comp_sub_mul _ he.1.ne', intervalIntegral.integral_comp_sub_left]
  have h1 := hperf.intervalIntegral_add_eq (x - 2 * π) 0
  rw [sub_add_cancel, zero_add] at h1
  rw [mul_one, mul_zero, sub_zero, h1, smul_eq_mul]

theorem continuous_smear (hm : Measurable f) (hper : ∀ x, f (x + 2 * π) = f x)
    (hf : IntegrableOn f (Ioc 0 (2 * π))) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
    Continuous (smear e f) := by
  have hi := intervalIntegrable_of_periodic hper hf
  have hprim := intervalIntegral.continuous_primitive hi 0
  have h : smear e f = fun x => (1 - e) * (e⁻¹ * ((∫ t in (0 : ℝ)..x, f t) -
      ∫ t in (0 : ℝ)..(x - e), f t)) + e / (2 * π) * ∫ t in (0 : ℝ)..2 * π, f t := by
    ext x
    rw [smear_eq hm hper hf he, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  rw [h]
  have h2 : Continuous fun x => ∫ t in (0 : ℝ)..(x - e), f t := hprim.comp (by fun_prop)
  fun_prop

theorem smear_periodic (hper : ∀ x, f (x + 2 * π) = f x) (e x : ℝ) :
    smear e f (x + 2 * π) = smear e f x := by
  unfold smear
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [add_sub_right_comm, hper]

theorem smear_pos (hm : Measurable f) (hper : ∀ x, f (x + 2 * π) = f x)
    (hf : IntegrableOn f (Ioc 0 (2 * π))) (h0 : ∀ x, 0 ≤ f x)
    (hpos : 0 < ∫ t in (0 : ℝ)..2 * π, f t) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    0 < smear e f x := by
  rw [smear_eq hm hper hf he]
  have h1 : 0 ≤ ∫ t in (x - e)..x, f t :=
    intervalIntegral.integral_nonneg (by linarith [he.1]) fun t _ => h0 t
  have h2 := he.1
  have h3 : 0 < 1 - e := by linarith [he.2]
  positivity

/-- The random rotation keeps the integral over a period. -/
theorem integral_smear (hm : Measurable f) (hper : ∀ x, f (x + 2 * π) = f x)
    (hf : IntegrableOn f (Ioc 0 (2 * π))) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..2 * π, smear e f x = ∫ x in (0 : ℝ)..2 * π, f x := by
  have hprob := isProbabilityMeasure_angleLaw he
  have hint : ∀ {g : ℝ → ℝ}, (∀ x, g (x + 2 * π) = g x) → ∀ s,
      ∫ x in Ioc 0 (2 * π), g (x - s) = ∫ x in (0 : ℝ)..2 * π, g x := fun {g} hg s => by
    have hperg : Function.Periodic g (2 * π) := hg
    rw [← intervalIntegral.integral_of_le two_pi_pos.le, intervalIntegral.integral_comp_sub_right]
    have h1 := hperg.intervalIntegral_add_eq (0 - s) 0
    rw [zero_add] at h1
    rw [← h1]
    ring_nf
  have hi : Integrable (fun z : ℝ × ℝ => f (z.1 - z.2))
      ((volume.restrict (Ioc 0 (2 * π))).prod (angleLaw e)) := by
    refine (integrable_prod_iff' (hm.comp (by fun_prop)).aestronglyMeasurable).2
      ⟨Eventually.of_forall fun s => ?_, ?_⟩
    · have h1 := (intervalIntegrable_of_periodic hper hf (0 - s) (2 * π - s)).comp_sub_right s
      have h2 : IntervalIntegrable (fun x => f (x - s)) volume 0 (2 * π) := by simpa using h1
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1 h2
    · have h1 : ∀ s, ∫ x in Ioc 0 (2 * π), ‖f (x - s)‖ = ∫ x in (0 : ℝ)..2 * π, ‖f x‖ :=
        hint (g := fun x => ‖f x‖) fun x => by simp only [hper]
      exact (integrable_const (∫ x in (0 : ℝ)..2 * π, ‖f x‖)).congr
        (Eventually.of_forall fun s => (h1 s).symm)
  rw [intervalIntegral.integral_of_le two_pi_pos.le]
  unfold smear
  rw [integral_integral_swap hi]
  rw [integral_congr_ae (Eventually.of_forall fun s => hint hper s)]
  simp

/-- The entropy does not increase under the random rotation. -/
theorem entropy_smear_le (hm : Measurable f) (hper : ∀ x, f (x + 2 * π) = f x)
    (hf : IntegrableOn f (Ioc 0 (2 * π))) (h0 : ∀ x, 0 ≤ f x)
    (hlog : IntegrableOn (fun x => f x * log (f x)) (Ioc 0 (2 * π))) {e : ℝ}
    (he : e ∈ Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..2 * π, smear e f x * log (smear e f x) ≤
      ∫ x in (0 : ℝ)..2 * π, f x * log (f x) := by
  have hprob := isProbabilityMeasure_angleLaw he
  have hm' : Measurable fun x => f x * log (f x) := hm.mul (measurable_log.comp hm)
  have hper' : ∀ x, f (x + 2 * π) * log (f (x + 2 * π)) = f x * log (f x) := fun x => by rw [hper]
  rw [← integral_smear hm' hper' hlog he]
  have hc := continuous_smear hm hper hf he
  refine integral_mono_on two_pi_pos.le
    ((continuous_mul_log.comp hc).intervalIntegrable _ _)
    ((continuous_smear hm' hper' hlog he).intervalIntegrable _ _) fun x _ => ?_
  exact convexOn_mul_log.map_integral_le continuous_mul_log.continuousOn isClosed_Ici
    (Eventually.of_forall fun s => h0 _) (integrable_angleLaw hm hper hf he.1 x)
    (integrable_angleLaw hm' hper' hlog he.1 x)

/-- Integrating a periodic function against the smeared density. -/
theorem lintegral_smear_mul (hm : Measurable f) (hper : ∀ x, f (x + 2 * π) = f x)
    (hf : IntegrableOn f (Ioc 0 (2 * π))) (h0 : ∀ x, 0 ≤ f x) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hgper : ∀ x, g (x + 2 * π) = g x) :
    ∫⁻ x in Ioc 0 (2 * π), ENNReal.ofReal (smear e f x) * g x =
      ∫⁻ s, (∫⁻ x in Ioc 0 (2 * π), ENNReal.ofReal (f x) * g (x + s)) ∂angleLaw e := by
  have hprob := isProbabilityMeasure_angleLaw he
  have e1 : ∀ x, ENNReal.ofReal (smear e f x) * g x =
      ∫⁻ s, ENNReal.ofReal (f (x - s)) * g x ∂angleLaw e := fun x => by
    have hms : Measurable fun s => f (x - s) := hm.comp (measurable_const.sub measurable_id)
    rw [lintegral_mul_const _ hms.ennreal_ofReal, smear,
      ofReal_integral_eq_lintegral_ofReal (integrable_angleLaw hm hper hf he.1 x)
        (Eventually.of_forall fun s => h0 _)]
  simp only [e1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr_ae (Eventually.of_forall fun s => ?_)
    have h1 := setLIntegral_add_right (f := fun x => ENNReal.ofReal (f (x - s)) * g x)
      (fun x => by rw [add_sub_right_comm, hper, hgper]) s
    simp only [add_sub_cancel_right] at h1
    exact h1.symm
  · exact ((hm.comp (by fun_prop : Measurable fun z : ℝ × ℝ => z.1 - z.2)).ennreal_ofReal.mul
      (hg.comp measurable_fst)).aemeasurable

end Smooth

/-! ### The rotated law -/

/-- The law `P` rotated by an independent random angle. -/
noncomputable def rotate (e : ℝ) (P : Measure (Fin N → ℝ)) : Measure (Fin N → ℝ) :=
  (P.prod (angleLaw e)).map fun z i => z.1 i + z.2

theorem measurable_rotate : Measurable fun (z : (Fin N → ℝ) × ℝ) (i : Fin N) => z.1 i + z.2 :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).add measurable_snd

theorem lawEnergy_rotate (P : Measure (Fin N → ℝ)) {e : ℝ}
    (he : e ∈ Ioo (0 : ℝ) 1) : lawEnergy (rotate e P) = lawEnergy P := by
  have hprob := isProbabilityMeasure_angleLaw he
  have hm : Measurable fun x : Fin N → ℝ =>
      ∑ i, ∑ j ∈ Finset.univ.erase i, pairEnergy (x i - x j) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      measurable_pairEnergy.comp (by fun_prop)
  have hm2 : Measurable fun z : (Fin N → ℝ) × ℝ =>
      ∑ i, ∑ j ∈ Finset.univ.erase i, pairEnergy (z.1 i + z.2 - (z.1 j + z.2)) :=
    hm.comp measurable_rotate
  rw [lawEnergy, rotate, lintegral_map hm measurable_rotate, lintegral_prod _ hm2.aemeasurable]
  simp only [add_sub_add_right_eq_sub, lintegral_const, measure_univ, mul_one]
  rfl

theorem hasDensity_rotate {P : Measure (Fin N → ℝ)} [IsProbabilityMeasure P] {ρ : ℝ → ℝ}
    (hm : Measurable ρ) (hper : ∀ x, ρ (x + 2 * π) = ρ x) (hρ : IntegrableOn ρ (Ioc 0 (2 * π)))
    (h0 : ∀ x, 0 ≤ ρ x) (hP : HasDensity P fun x => ENNReal.ofReal (ρ x)) {e : ℝ}
    (he : e ∈ Ioo (0 : ℝ) 1) :
    HasDensity (rotate e P) fun x => ENNReal.ofReal (smear e ρ x) := by
  have hprob := isProbabilityMeasure_angleLaw he
  intro g hg hgper
  rw [lintegral_smear_mul hm hper hρ h0 he hg hgper]
  have e1 : ∀ i : Fin N, ∫⁻ x, g (x i) ∂rotate e P =
      ∫⁻ s, ∫⁻ x, g (x i + s) ∂P ∂angleLaw e := fun i => by
    have h1 : Measurable fun x : Fin N → ℝ => g (x i) := hg.comp (measurable_pi_apply i)
    have h2 : Measurable fun z : (Fin N → ℝ) × ℝ => g (z.1 i + z.2) := h1.comp measurable_rotate
    rw [rotate, lintegral_map h1 measurable_rotate, lintegral_prod_symm _ h2.aemeasurable]
  simp only [e1]
  rw [← lintegral_finsetSum _ fun i _ => ?_]
  · refine lintegral_congr_ae (Eventually.of_forall fun s => ?_)
    exact hP (fun x => g (x + s)) (hg.comp (by fun_prop)) fun x => by rw [add_right_comm, hgper]
  · have h2 : Measurable fun z : ℝ × (Fin N → ℝ) => g (z.2 i + z.1) :=
      hg.comp (((measurable_pi_apply i).comp measurable_snd).add measurable_fst)
    exact h2.lintegral_prod_right'

/-! ### Lower semicontinuity of the self-energy -/

theorem continuous_pairEnergy : Continuous pairEnergy := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hs : Continuous fun t : ℝ => 2 * sin (t / 2) := by fun_prop
  by_cases h : sin (t / 2) = 0
  · have h1 : pairEnergy t = ⊤ := ite_eq_left h
    rw [ContinuousAt, h1, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    have h2 : ∀ᶠ t' in 𝓝 t, |2 * sin (t' / 2)| < exp (log 2 - (M + 1)) := by
      have h3 : Tendsto (fun t : ℝ => |2 * sin (t / 2)|) (𝓝 t) (𝓝 |2 * sin (t / 2)|) :=
        hs.abs.tendsto t
      rw [h, mul_zero, abs_zero] at h3
      exact h3.eventually (gt_mem_nhds (exp_pos _))
    filter_upwards [h2] with t' ht'
    unfold pairEnergy
    split_ifs with h4
    · exact ENNReal.coe_lt_top
    · have h5 : 0 < |2 * sin (t' / 2)| := abs_pos.2 (mul_ne_zero two_ne_zero h4)
      have h6 := log_lt_log h5 ht'
      rw [log_exp, log_abs] at h6
      rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal, chordLog]
      linarith
  · have h1 : pairEnergy =ᶠ[𝓝 t] fun t => ENNReal.ofReal (log 2 - chordLog t) := by
      have h2 : ContinuousAt (fun t : ℝ => sin (t / 2)) t := by fun_prop
      filter_upwards [h2.eventually_ne h] with t' ht'
      exact ite_eq_right ht'
    refine ContinuousAt.congr ?_ h1.symm
    refine ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.sub ?_)
    exact hs.continuousAt.log (mul_ne_zero two_ne_zero h)

/-- The self-energy with both points shifted by small random amounts. -/
noncomputable def shiftedEnergy (r : ℝ → ℝ≥0∞) (e : ℝ) : ℝ≥0∞ :=
  ∫⁻ σ in Ioc (0 : ℝ) 1, ∫⁻ x in Ioc 0 (2 * π), r x * ∫⁻ σ' in Ioc (0 : ℝ) 1,
    ∫⁻ y in Ioc 0 (2 * π), r y * pairEnergy (x + e * σ - (y + e * σ'))

theorem shiftedEnergy_eq {r : ℝ → ℝ≥0∞} (hr : Measurable r) (e : ℝ) : shiftedEnergy r e =
    ∫⁻ z : ℝ × ℝ × ℝ × ℝ, r z.2.1 * (r z.2.2.2 *
      pairEnergy (z.2.1 + e * z.1 - (z.2.2.2 + e * z.2.2.1)))
      ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod ((volume.restrict (Ioc 0 (2 * π))).prod
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc 0 (2 * π)))))) := by
  have hK : Measurable fun z : ℝ × ℝ × ℝ × ℝ => r z.2.2.2 *
      pairEnergy (z.2.1 + e * z.1 - (z.2.2.2 + e * z.2.2.1)) :=
    (hr.comp (by fun_prop)).mul (measurable_pairEnergy.comp (by fun_prop))
  have hF : Measurable fun z : ℝ × ℝ × ℝ × ℝ => r z.2.1 * (r z.2.2.2 *
      pairEnergy (z.2.1 + e * z.1 - (z.2.2.2 + e * z.2.2.1))) := (hr.comp (by fun_prop)).mul hK
  rw [lintegral_prod _ hF.aemeasurable, shiftedEnergy]
  refine lintegral_congr fun σ => ?_
  have hF1 : Measurable fun z : ℝ × ℝ × ℝ => r z.1 * (r z.2.2 *
      pairEnergy (z.1 + e * σ - (z.2.2 + e * z.2.1))) :=
    hF.comp (by fun_prop : Measurable fun z : ℝ × ℝ × ℝ => (σ, z))
  rw [lintegral_prod _ hF1.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hF2 : Measurable fun z : ℝ × ℝ => r z.2 * pairEnergy (x + e * σ - (z.2 + e * z.1)) :=
    hK.comp (by fun_prop : Measurable fun z : ℝ × ℝ => (σ, x, z))
  have e2 := lintegral_const_mul (μ := (volume.restrict (Ioc (0 : ℝ) 1)).prod
    (volume.restrict (Ioc 0 (2 * π)))) (r x) hF2
  rw [lintegral_prod _ hF2.aemeasurable] at e2
  exact e2.symm

theorem shiftedEnergy_zero (r : ℝ → ℝ≥0∞) (hr : Measurable r) :
    shiftedEnergy r 0 = selfEnergy r := by
  simp only [shiftedEnergy, zero_mul, add_zero, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
    selfEnergy]
  refine lintegral_congr fun x => ?_
  have h1 : Measurable fun y => r y * pairEnergy (x - y) :=
    hr.mul (measurable_pairEnergy.comp (measurable_const.sub measurable_id))
  rw [← lintegral_const_mul _ h1]
  simp only [mul_assoc]

/-- Fatou's lemma for the self-energy. -/
theorem selfEnergy_le_liminf {r : ℝ → ℝ≥0∞} (hr : Measurable r) (hr' : ∀ x, r x ≠ ⊤) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    selfEnergy r ≤ liminf (fun n => shiftedEnergy r (e n)) atTop := by
  rw [← shiftedEnergy_zero r hr]
  simp only [shiftedEnergy_eq hr]
  refine le_trans (lintegral_mono fun z => ?_) (lintegral_liminf_le fun n => ?_)
  · refine le_of_eq (Tendsto.liminf_eq ?_).symm
    refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul ?_ (Or.inr (hr' _))) (Or.inr (hr' _))
    have h1 : Continuous fun a : ℝ => pairEnergy (z.2.1 + a * z.1 - (z.2.2.2 + a * z.2.2.1)) :=
      continuous_pairEnergy.comp (by fun_prop)
    exact (h1.tendsto 0).comp he
  · exact (hr.comp (by fun_prop)).mul
      ((hr.comp (by fun_prop)).mul (measurable_pairEnergy.comp (by fun_prop)))

/-- The self-energy of the smeared density is at least `(1 - e) ^ 2` times the shifted energy. -/
theorem shiftedEnergy_le {ρ : ℝ → ℝ} (hm : Measurable ρ) (hper : ∀ x, ρ (x + 2 * π) = ρ x)
    (hρ : IntegrableOn ρ (Ioc 0 (2 * π))) (h0 : ∀ x, 0 ≤ ρ x) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - e) * (ENNReal.ofReal (1 - e) *
      shiftedEnergy (fun x => ENNReal.ofReal (ρ x)) e) ≤
      selfEnergy fun x => ENNReal.ofReal (smear e ρ x) := by
  set c := ENNReal.ofReal (1 - e) with hc
  have hprob := isProbabilityMeasure_angleLaw he
  have hrm : Measurable fun x => ENNReal.ofReal (ρ x) := hm.ennreal_ofReal
  have hsm : Measurable fun x => ENNReal.ofReal (smear e ρ x) :=
    (continuous_smear hm hper hρ he).measurable.ennreal_ofReal
  -- integrate over the second point
  set G : ℝ → ℝ≥0∞ := fun x => ∫⁻ y in Ioc 0 (2 * π), ENNReal.ofReal (smear e ρ y) *
    pairEnergy (x - y) with hG
  have hGm : Measurable G := by
    have h1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (smear e ρ z.2) * pairEnergy (z.1 - z.2) :=
      (hsm.comp measurable_snd).mul (measurable_pairEnergy.comp (by fun_prop))
    exact h1.lintegral_prod_right'
  have hGper : ∀ x, G (x + 2 * π) = G x := fun x => by
    simp only [hG, add_sub_right_comm, pairEnergy_add_two_pi]
  have hG2 : ∀ x, c * ∫⁻ σ' in Ioc (0 : ℝ) 1, ∫⁻ y in Ioc 0 (2 * π), ENNReal.ofReal (ρ y) *
      pairEnergy (x - (y + e * σ')) ≤ G x := fun x => by
    rw [hG]
    simp only
    have hK : ∀ y, pairEnergy (x - (y + 2 * π)) = pairEnergy (x - y) := fun y => by
      rw [← pairEnergy_add_two_pi (x - (y + 2 * π))]
      ring_nf
    have h1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.2) * pairEnergy (x - (z.2 + z.1)) :=
      (hrm.comp measurable_snd).mul (measurable_pairEnergy.comp (by fun_prop))
    rw [lintegral_smear_mul hm hper hρ h0 he (g := fun y => pairEnergy (x - y))
      (measurable_pairEnergy.comp (by fun_prop)) hK, lintegral_angleLaw e
      (f := fun s => ∫⁻ y in Ioc 0 (2 * π), ENNReal.ofReal (ρ y) * pairEnergy (x - (y + s)))
      h1.lintegral_prod_right']
    exact le_self_add
  have e1 : selfEnergy (fun x => ENNReal.ofReal (smear e ρ x)) =
      ∫⁻ x in Ioc 0 (2 * π), ENNReal.ofReal (smear e ρ x) * G x := by
    refine lintegral_congr fun x => ?_
    have h1 : Measurable fun y => ENNReal.ofReal (smear e ρ y) * pairEnergy (x - y) :=
      hsm.mul (measurable_pairEnergy.comp (measurable_const.sub measurable_id))
    simp only [hG]
    rw [← lintegral_const_mul _ h1]
    simp only [mul_assoc]
  rw [e1, lintegral_smear_mul hm hper hρ h0 he hGm hGper, lintegral_angleLaw e]
  · refine le_trans ?_ le_self_add
    refine mul_le_mul_right ?_ c
    have hmeas : Measurable fun σ => ∫⁻ x in Ioc 0 (2 * π), ENNReal.ofReal (ρ x) *
        G (x + e * σ) := by
      have h1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.2) * G (z.2 + e * z.1) :=
        (hrm.comp measurable_snd).mul (hGm.comp (by fun_prop))
      exact h1.lintegral_prod_right'
    rw [shiftedEnergy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun σ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (hG2 _) _
  · have h1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.2) * G (z.2 + z.1) :=
      (hrm.comp measurable_snd).mul (hGm.comp (by fun_prop))
    exact h1.lintegral_prod_right'

/-- **Theorem L on the circle, extended form.**  Let `ρ ≥ 0` be measurable and `2π`-periodic with
`∫_0^{2π} ρ = N ≥ 1` and `ρ log ρ` integrable on `(0, 2π]`, and let `P` be any law of `N` points, read
modulo `2π`, with one-particle density `ρ` and finite energy.  Then
`∬ ρ ρ (-log |sin|) ≤ E_P ∑_{i ≠ j} (-log |sin|) + ∫ ρ log ρ + N log (4 π)`. -/
theorem selfEnergy_le (hN : 0 < N) {ρ : ℝ → ℝ} (hm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hper : ∀ x, ρ (x + 2 * π) = ρ x) (hρ : IntegrableOn ρ (Ioc 0 (2 * π)))
    (hmass : ∫ x in (0 : ℝ)..2 * π, ρ x = N)
    (hlog : IntegrableOn (fun x => ρ x * log (ρ x)) (Ioc 0 (2 * π)))
    (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P]
    (hP : HasDensity P fun x => ENNReal.ofReal (ρ x)) (hfin : lawEnergy P ≠ ⊤) :
    selfEnergy (fun x => ENNReal.ofReal (ρ x)) ≤ ENNReal.ofReal ((lawEnergy P).toReal +
      (∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x)) + N * log (4 * π)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set B := ENNReal.ofReal ((lawEnergy P).toReal + (∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x)) +
    N * log (4 * π)) with hB
  have key : ∀ e ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - e) * (ENNReal.ofReal (1 - e) *
      shiftedEnergy (fun x => ENNReal.ofReal (ρ x)) e) ≤ B := by
    intro e he
    have hprob := isProbabilityMeasure_angleLaw he
    have hprob2 : IsProbabilityMeasure (rotate e P) :=
      (Measure.isProbabilityMeasure_map_iff measurable_rotate.aemeasurable).2 inferInstance
    refine (shiftedEnergy_le hm hper hρ h0 he).trans ?_
    have h1 := selfEnergy_le_of_continuous hN (continuous_smear hm hper hρ he)
      (smear_pos hm hper hρ h0 (by rw [hmass]; exact hN') he) (smear_periodic hper e)
      (by rw [integral_smear hm hper hρ he, hmass]) (rotate e P)
      (hasDensity_rotate hm hper hρ h0 hP he) (by rwa [lawEnergy_rotate P he])
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [lawEnergy_rotate P he]
    have h2 := entropy_smear_le hm hper hρ h0 hlog he
    linarith
  -- a sequence of angles
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact h1.inv_tendsto_atTop.congr fun n => by simp [he]
  have heI : ∀ n, e n ∈ Ioo (0 : ℝ) 1 := fun n => by
    have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by positivity, by rw [he]; simp only; rw [div_lt_one (by positivity)]; linarith⟩
  refine (selfEnergy_le_liminf hm.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top) he0).trans ?_
  have hc : ∀ n, shiftedEnergy (fun x => ENNReal.ofReal (ρ x)) (e n) ≤
      (ENNReal.ofReal (1 - e n))⁻¹ * ((ENNReal.ofReal (1 - e n))⁻¹ * B) := fun n => by
    have h1 := key (e n) (heI n)
    have h2 : ENNReal.ofReal (1 - e n) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      linarith [(heI n).2]
    have h3 : ENNReal.ofReal (1 - e n) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl h2)
      (Or.inl h3), ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h3)]
    refine le_trans (le_of_eq ?_) h1
    ring
  have hlim : Tendsto (fun n => (ENNReal.ofReal (1 - e n))⁻¹ * ((ENNReal.ofReal (1 - e n))⁻¹ * B))
      atTop (𝓝 B) := by
    have h1 : Tendsto (fun n => (ENNReal.ofReal (1 - e n))⁻¹) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n => ENNReal.ofReal (1 - e n)) atTop (𝓝 (ENNReal.ofReal (1 - 0))) :=
        ENNReal.tendsto_ofReal (tendsto_const_nhds.sub he0)
      rw [sub_zero, ENNReal.ofReal_one] at h2
      simpa using h2.inv
    have h3 := ENNReal.Tendsto.mul_const (b := B) h1 (Or.inl one_ne_zero)
    rw [one_mul] at h3
    have h4 := ENNReal.Tendsto.mul h1 (Or.inl one_ne_zero) h3 (Or.inr ENNReal.one_ne_top)
    rwa [one_mul] at h4
  exact (liminf_le_liminf (Eventually.of_forall hc)).trans_eq hlim.liminf_eq

end LogGas

#print axioms LogGas.selfEnergy_le
