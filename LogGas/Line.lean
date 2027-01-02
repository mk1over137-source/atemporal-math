/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import LogGas.Circle

@[expose] public section

/-!
# Theorem L on the line

The change of variables `θ = 2 arctan x` carries the line to the circle.  The one-body terms
`log (1 + x ^ 2)` of the pair energy, of the self-energy and of the entropy cancel exactly.
-/

open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped ENNReal

namespace LogGas

variable {N : ℕ}

/-! ### The change of variables -/

/-- The map `x ↦ 2 arctan x` from the line to the circle. -/
noncomputable def cayley (x : ℝ) : ℝ := 2 * arctan x

theorem measurable_cayley : Measurable cayley := measurable_arctan.const_mul 2

theorem hasDerivAt_cayley (x : ℝ) : HasDerivAt cayley (2 / (1 + x ^ 2)) x := by
  have h := (hasDerivAt_arctan x).const_mul 2
  rwa [mul_one_div] at h

theorem cayley_injective : Function.Injective cayley := fun _ _ h =>
  arctan_injective (mul_left_cancel₀ two_ne_zero h)

theorem image_cayley : cayley '' univ = Ioo (-π) π := by
  ext t
  simp only [image_univ, Set.mem_range, Set.mem_Ioo, cayley]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨by linarith [neg_pi_div_two_lt_arctan x], by linarith [arctan_lt_pi_div_two x]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨tan (t / 2), by rw [arctan_tan (by linarith) (by linarith)]; ring⟩

theorem one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

theorem abs_cayley_deriv (x : ℝ) : |2 / (1 + x ^ 2)| = 2 / (1 + x ^ 2) :=
  abs_of_pos (div_pos two_pos (one_add_sq_pos x))

theorem lintegral_cayley {g : ℝ → ℝ≥0∞} (hg : ∀ t, g (t + 2 * π) = g t) :
    ∫⁻ t in Ioc 0 (2 * π), g t = ∫⁻ x, ENNReal.ofReal (2 / (1 + x ^ 2)) * g (cayley x) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ => (hasDerivAt_cayley x).hasDerivWithinAt) cayley_injective.injOn g
  rw [image_cayley, Measure.restrict_univ] at h
  simp only [abs_cayley_deriv] at h
  rw [← h, ← setLIntegral_Ioc_periodic hg (-π), show -π + 2 * π = π by ring]
  exact setLIntegral_congr Ioo_ae_eq_Ioc.symm

theorem integrableOn_cayley {g : ℝ → ℝ} (hg : ∀ t, g (t + 2 * π) = g t) :
    IntegrableOn g (Ioc 0 (2 * π)) ↔ Integrable fun x => 2 / (1 + x ^ 2) * g (cayley x) := by
  have hper : Function.Periodic g (2 * π) := hg
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_cayley x).hasDerivWithinAt) cayley_injective.injOn g
  rw [image_cayley, integrableOn_univ] at h
  simp only [abs_cayley_deriv, smul_eq_mul] at h
  have h2 := hper.intervalIntegrable_iff (t₁ := 0) (t₂ := -π)
  rw [zero_add, show -π + 2 * π = π by ring,
    intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le,
    intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [pi_pos])] at h2
  rw [h2, h]

theorem integral_cayley {g : ℝ → ℝ} (hg : ∀ t, g (t + 2 * π) = g t) :
    ∫ t in (0 : ℝ)..2 * π, g t = ∫ x, 2 / (1 + x ^ 2) * g (cayley x) := by
  have hper : Function.Periodic g (2 * π) := hg
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_cayley x).hasDerivWithinAt) cayley_injective.injOn g
  rw [image_cayley, Measure.restrict_univ] at h
  simp only [abs_cayley_deriv, smul_eq_mul] at h
  have h2 := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at h2
  rw [← h, h2, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo]

/-- The one-body term. -/
noncomputable def bodyLog (x : ℝ) : ℝ := log (1 + x ^ 2) / 2

theorem measurable_bodyLog : Measurable bodyLog := by
  unfold bodyLog
  fun_prop

theorem bodyLog_nonneg (x : ℝ) : 0 ≤ bodyLog x :=
  div_nonneg (log_nonneg (by nlinarith [sq_nonneg x])) two_pos.le

theorem two_mul_sin_cayley_sub (x y : ℝ) : 2 * sin ((cayley x - cayley y) / 2) =
    2 * (x - y) / (√(1 + x ^ 2) * √(1 + y ^ 2)) := by
  have hx : √(1 + x ^ 2) ≠ 0 := (sqrt_pos.2 (one_add_sq_pos x)).ne'
  have hy : √(1 + y ^ 2) ≠ 0 := (sqrt_pos.2 (one_add_sq_pos y)).ne'
  have h : (cayley x - cayley y) / 2 = arctan x - arctan y := by
    unfold cayley
    ring
  rw [h, sin_sub, sin_arctan, cos_arctan, sin_arctan, cos_arctan]
  field_simp

theorem chordLog_cayley_sub {x y : ℝ} (h : x ≠ y) : chordLog (cayley x - cayley y) =
    log 2 - (bodyLog x + bodyLog y - log |x - y|) := by
  have hx : √(1 + x ^ 2) ≠ 0 := (sqrt_pos.2 (one_add_sq_pos x)).ne'
  have hy : √(1 + y ^ 2) ≠ 0 := (sqrt_pos.2 (one_add_sq_pos y)).ne'
  have h1 : x - y ≠ 0 := sub_ne_zero.2 h
  rw [chordLog, two_mul_sin_cayley_sub, log_div (mul_ne_zero two_ne_zero h1) (mul_ne_zero hx hy),
    log_mul two_ne_zero h1, log_mul hx hy, log_sqrt (one_add_sq_pos x).le,
    log_sqrt (one_add_sq_pos y).le, log_abs, bodyLog, bodyLog]
  ring

theorem log_abs_sub_le (x y : ℝ) : log |x - y| ≤ bodyLog x + bodyLog y := by
  rcases eq_or_ne x y with rfl | h
  · simp only [sub_self, abs_zero, log_zero]
    exact add_nonneg (bodyLog_nonneg x) (bodyLog_nonneg x)
  · have h1 := chordLog_cayley_sub h
    have h2 := log_two_sub_nonneg (cayley x - cayley y)
    linarith

theorem pairEnergy_cayley_sub {x y : ℝ} (h : x ≠ y) : pairEnergy (cayley x - cayley y) =
    ENNReal.ofReal (bodyLog x + bodyLog y - log |x - y|) := by
  have hx : √(1 + x ^ 2) ≠ 0 := (sqrt_pos.2 (one_add_sq_pos x)).ne'
  have hy : √(1 + y ^ 2) ≠ 0 := (sqrt_pos.2 (one_add_sq_pos y)).ne'
  have h1 : sin ((cayley x - cayley y) / 2) ≠ 0 := fun h0 => by
    have h2 := two_mul_sin_cayley_sub x y
    rw [h0, mul_zero] at h2
    exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h)) (mul_ne_zero hx hy) h2.symm
  rw [pairEnergy, ite_eq_right h1, chordLog_cayley_sub h]
  congr 1
  ring

/-- The density on the circle. -/
noncomputable def circleDensity (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ρ (tan (t / 2)) * ((1 + tan (t / 2) ^ 2) / 2)

theorem circleDensity_add_two_pi (ρ : ℝ → ℝ) (t : ℝ) :
    circleDensity ρ (t + 2 * π) = circleDensity ρ t := by
  have h : (t + 2 * π) / 2 = t / 2 + π := by ring
  rw [circleDensity, h, tan_add_pi, circleDensity]

theorem circleDensity_cayley (ρ : ℝ → ℝ) (x : ℝ) :
    circleDensity ρ (cayley x) = ρ x * ((1 + x ^ 2) / 2) := by
  have h : cayley x / 2 = arctan x := by
    unfold cayley
    ring
  rw [circleDensity, h, tan_arctan]

theorem measurable_circleDensity {ρ : ℝ → ℝ} (hm : Measurable ρ) : Measurable (circleDensity ρ) := by
  have h : Measurable fun t : ℝ => tan (t / 2) := by
    simp only [tan_eq_sin_div_cos]
    fun_prop
  exact (hm.comp h).mul (((h.pow_const 2).const_add 1).div_const 2)

theorem deriv_mul_circleDensity (ρ : ℝ → ℝ) (x : ℝ) :
    2 / (1 + x ^ 2) * circleDensity ρ (cayley x) = ρ x := by
  have := (one_add_sq_pos x).ne'
  rw [circleDensity_cayley]
  field_simp

theorem deriv_mul_entropy {ρ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (x : ℝ) :
    2 / (1 + x ^ 2) * (circleDensity ρ (cayley x) * log (circleDensity ρ (cayley x))) =
      ρ x * log (ρ x) + 2 * (ρ x * bodyLog x) - ρ x * log 2 := by
  rw [← mul_assoc, deriv_mul_circleDensity, circleDensity_cayley]
  rcases (h0 x).eq_or_lt with h | h
  · rw [← h]
    ring
  · have h1 := one_add_sq_pos x
    rw [log_mul h.ne' (by positivity), log_div h1.ne' two_ne_zero, bodyLog]
    ring

/-- **Theorem L on the line.**  Let `ρ ≥ 0` be measurable on `ℝ` with `∫ ρ = N ≥ 1`,
`∫ ρ log (1 + |x|) < ∞` and `∫ ρ log⁺ ρ < ∞`, and let `P` be any law of `N` points of the line with
one-particle density `ρ`, almost surely distinct, with finite energy (if the energy is infinite there
is nothing to prove).  Then `ρ log ρ` and `ρ(x) ρ(y) log |x - y|` are integrable and
`E_P ∑_{i ≠ j} -log |x_i - x_j| - ∬ ρ(x) ρ(y) (-log |x - y|) dx dy ≥ -∫ ρ log ρ - N log (2π)`. -/
theorem theoremL_line (hN : 0 < N) {ρ : ℝ → ℝ} (hm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hmass : ∫ x, ρ x = N) (hmom : Integrable fun x => ρ x * log (1 + |x|))
    (hent : Integrable fun x => ρ x * log⁺ (ρ x))
    (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P]
    (hP : ∑ i, P.map (fun x => x i) = volume.withDensity fun x => ENNReal.ofReal (ρ x))
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j)
    (hint : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j|) P) :
    Integrable (fun x => ρ x * log (ρ x)) ∧
    Integrable (fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * log |z.1 - z.2|) ∧
    -(∫ x, ρ x * log (ρ x)) - N * log (2 * π) ≤
      ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| ∂P -
      ∫ x, ∫ y, ρ x * ρ y * -log |x - y| := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := two_pi_pos
  have hρ : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hmass]; exact hN'.ne')
  -- the one-body term is integrable
  have hbody : Integrable fun x => ρ x * bodyLog x := by
    refine hmom.mono' (hm.mul measurable_bodyLog).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_of_nonneg (mul_nonneg (h0 x) (bodyLog_nonneg x))]
    refine mul_le_mul_of_nonneg_left ?_ (h0 x)
    have h1 : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
    have h2 := log_le_log (one_add_sq_pos x) h1
    rw [log_pow] at h2
    push_cast at h2
    rw [bodyLog]
    linarith
  -- the entropy is finite
  have hlog : Integrable fun x => ρ x * log (ρ x) := by
    have h1 : Integrable fun x => ρ x * log ((1 + x ^ 2)⁻¹) := by
      refine (hbody.const_mul (-2)).congr (Eventually.of_forall fun x => ?_)
      simp only [bodyLog]
      rw [log_inv]
      ring
    exact integrable_of_le_of_le
      (g₁ := fun x => ρ x * log ((1 + x ^ 2)⁻¹) + ρ x - (1 + x ^ 2)⁻¹)
      (g₂ := fun x => ρ x * log⁺ (ρ x)) (hm.mul (measurable_log.comp hm)).aestronglyMeasurable
      (Eventually.of_forall fun x => mul_log_ge (h0 x) (inv_pos.2 (one_add_sq_pos x)))
      (Eventually.of_forall fun x => mul_log_le_posLog (h0 x))
      ((h1.add hρ).sub integrable_inv_one_add_sq) hent
  refine ⟨hlog, ?_⟩
  -- the density on the circle
  set r := circleDensity ρ with hr
  have hrm : Measurable r := measurable_circleDensity hm
  have hr0 : ∀ t, 0 ≤ r t := fun t => mul_nonneg (h0 _) (by positivity)
  have hrper : ∀ t, r (t + 2 * π) = r t := circleDensity_add_two_pi ρ
  have hrper2 : ∀ t, r (t + 2 * π) * log (r (t + 2 * π)) = r t * log (r t) := fun t => by
    rw [hrper]
  have hri : IntegrableOn r (Ioc 0 (2 * π)) := by
    rw [integrableOn_cayley hrper]
    simp only [hr, deriv_mul_circleDensity]
    exact hρ
  have hrmass : ∫ t in (0 : ℝ)..2 * π, r t = N := by
    rw [integral_cayley hrper]
    simp only [hr, deriv_mul_circleDensity]
    exact hmass
  have hrlog : IntegrableOn (fun t => r t * log (r t)) (Ioc 0 (2 * π)) := by
    rw [integrableOn_cayley (g := fun t => r t * log (r t)) hrper2]
    simp only [hr, deriv_mul_entropy h0]
    exact (hlog.add (hbody.const_mul 2)).sub (hρ.mul_const _)
  have hrent : ∫ t in (0 : ℝ)..2 * π, r t * log (r t) =
      (∫ x, ρ x * log (ρ x)) + 2 * (∫ x, ρ x * bodyLog x) - N * log 2 := by
    rw [integral_cayley (g := fun t => r t * log (r t)) hrper2]
    simp only [hr, deriv_mul_entropy h0]
    rw [MeasureTheory.integral_sub (f := fun x => ρ x * log (ρ x) + 2 * (ρ x * bodyLog x))
      (hlog.add (hbody.const_mul 2)) (hρ.mul_const _), MeasureTheory.integral_add hlog
      (hbody.const_mul 2), MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const, hmass]
  -- the law on the circle
  set f : (Fin N → ℝ) → Fin N → ℝ := fun x i => cayley (x i) with hf
  have hfm : Measurable f := measurable_pi_iff.2 fun i =>
    measurable_cayley.comp (measurable_pi_apply i)
  have hprob : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).2 inferInstance
  have hPd : HasDensity (P.map f) fun t => ENNReal.ofReal (r t) := by
    intro g hg hgper
    have h1 : ∀ i, ∫⁻ x, g (x i) ∂P.map f = ∫⁻ x, (fun t => g (cayley t)) (x i) ∂P := fun i => by
      have h2 : Measurable fun x : Fin N → ℝ => g (x i) := hg.comp (measurable_pi_apply i)
      rw [lintegral_map h2 hfm]
    simp only [h1]
    have h3 : Measurable fun t => g (cayley t) := hg.comp measurable_cayley
    rw [sum_lintegral_marginal (g := fun t => g (cayley t)) hP h3,
      lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal h3,
      lintegral_cayley (g := fun t => ENNReal.ofReal (r t) * g t) fun t => by rw [hrper, hgper]]
    refine lintegral_congr fun x => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_pos two_pos (one_add_sq_pos x)).le, hr,
      deriv_mul_circleDensity]
    rfl
  -- one-body integrals under the law
  have hbody' : Integrable bodyLog (volume.withDensity fun x => ENNReal.ofReal (ρ x)) := by
    rw [integrable_withDensity_iff hm.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine hbody.congr (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (h0 x)]
    ring
  obtain ⟨hwi, hwsum⟩ := sum_integral_marginal hP measurable_bodyLog hbody'
  have hwval : ∫ x, bodyLog x ∂(volume.withDensity fun x => ENNReal.ofReal (ρ x)) =
      ∫ x, ρ x * bodyLog x := by
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
  -- the energy of the law
  set E := ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| ∂P with hE
  obtain ⟨h0E, hlaw⟩ : 0 ≤ 2 * (N - 1) * (∫ x, ρ x * bodyLog x) + E ∧ lawEnergy (P.map f) =
      ENNReal.ofReal (2 * (N - 1) * (∫ x, ρ x * bodyLog x) + E) := by
    have h1 := lintegral_pair_eq (P := P) (w := bodyLog) (K := fun x y => log |x - y|)
      log_abs_sub_le hwi hint
    rw [hwsum, hwval] at h1
    refine ⟨h1.1, ?_⟩
    rw [hE, ← h1.2, lawEnergy]
    have hEm : Measurable fun x : Fin N → ℝ =>
        ∑ i, ∑ j ∈ Finset.univ.erase i, pairEnergy (x i - x j) :=
      Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        measurable_pairEnergy.comp (by fun_prop)
    rw [lintegral_map hEm hfm]
    refine lintegral_congr_ae ?_
    filter_upwards [hne] with x hx
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    exact pairEnergy_cayley_sub (hx i j (Finset.ne_of_mem_erase hj).symm)
  have key := selfEnergy_le hN hrm hr0 hrper hri hrmass hrlog (P.map f) hPd
    (by rw [hlaw]; exact ENNReal.ofReal_ne_top)
  rw [hlaw, ENNReal.toReal_ofReal h0E] at key
  have hBnn := entropy_nonneg hN hr0 hri hrmass hrlog
  have hKm : Measurable fun z : ℝ × ℝ => log |z.1 - z.2| := by fun_prop
  have key2 := real_form (μ := volume) (w := bodyLog) (K := fun z => log |z.1 - z.2|) hm
    measurable_bodyLog hKm h0 hρ hbody (fun z => log_abs_sub_le z.1 z.2) (by linarith)
    (le_trans (le_of_eq ?_) key)
  · refine ⟨key2.1, ?_⟩
    have h1 := key2.2
    rw [hmass, hrent] at h1
    simp only [mul_neg, MeasureTheory.integral_neg]
    have h2 : log (4 * π) = log 2 + log (2 * π) := by
      rw [← log_mul two_ne_zero hpi.ne']
      ring_nf
    rw [h2] at h1
    nlinarith [h1]
  · -- the self-energy
    rw [selfEnergy, lintegral_cayley]
    · refine lintegral_congr fun x => ?_
      rw [lintegral_cayley]
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume x] with y hy
        rw [pairEnergy_cayley_sub hy.symm, ← deriv_mul_circleDensity ρ x,
          ← deriv_mul_circleDensity ρ y, ENNReal.ofReal_mul (div_pos two_pos (one_add_sq_pos x)).le,
          ENNReal.ofReal_mul (div_pos two_pos (one_add_sq_pos y)).le]
        ring
      · intro t
        rw [hrper, ← pairEnergy_add_two_pi (cayley x - (t + 2 * π))]
        ring_nf
    · intro t
      simp only [hrper, add_sub_right_comm, pairEnergy_add_two_pi]

end LogGas

#print axioms LogGas.theoremL_line
