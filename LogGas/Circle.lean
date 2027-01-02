/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import LogGas.General

@[expose] public section

/-!
# Theorem L on the circle for arbitrary densities

The final statement `theoremL_circle`, with real integrals only, and the lemmas that pass from the
extended form to the real form (used again for the line).
-/

open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped ENNReal

namespace LogGas

variable {N : ℕ}

/-! ### From the extended form to the real form -/

theorem real_form {μ : Measure ℝ} [SFinite μ] {ρ w : ℝ → ℝ} {K : ℝ × ℝ → ℝ} (hρm : Measurable ρ)
    (hwm : Measurable w) (hKm : Measurable K) (h0 : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ μ)
    (hw : Integrable (fun x => ρ x * w x) μ) (hK : ∀ z, K z ≤ w z.1 + w z.2) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (ρ x) * ENNReal.ofReal (ρ y) *
      ENNReal.ofReal (w x + w y - K (x, y)) ∂μ) ∂μ ≤ ENNReal.ofReal B) :
    Integrable (fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * K z) (μ.prod μ) ∧
      2 * (∫ x, ρ x ∂μ) * (∫ x, ρ x * w x ∂μ) - ∫ x, (∫ y, ρ x * ρ y * K (x, y) ∂μ) ∂μ ≤ B := by
  set F : ℝ × ℝ → ℝ := fun z => ρ z.1 * ρ z.2 * (w z.1 + w z.2 - K z) with hF
  have hFm : Measurable F := ((hρm.comp measurable_fst).mul (hρm.comp measurable_snd)).mul
    (((hwm.comp measurable_fst).add (hwm.comp measurable_snd)).sub hKm)
  have hF0 : ∀ z, 0 ≤ F z := fun z =>
    mul_nonneg (mul_nonneg (h0 _) (h0 _)) (sub_nonneg.2 (hK z))
  have e1 : ∫⁻ z, ENNReal.ofReal (F z) ∂μ.prod μ ≤ ENNReal.ofReal B := by
    rw [lintegral_prod _ hFm.ennreal_ofReal.aemeasurable]
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    rw [hF, ← ENNReal.ofReal_mul (h0 x), ← ENNReal.ofReal_mul (mul_nonneg (h0 x) (h0 y))]
  have hFi : Integrable F (μ.prod μ) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)]
    exact e1.trans_lt ENNReal.ofReal_lt_top
  have hFB : ∫ z, F z ∂μ.prod μ ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hFm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB e1
  have hA1 : Integrable (fun z : ℝ × ℝ => ρ z.1 * w z.1 * ρ z.2) (μ.prod μ) := hw.mul_prod hρ
  have hA2 : Integrable (fun z : ℝ × ℝ => ρ z.1 * (ρ z.2 * w z.2)) (μ.prod μ) := hρ.mul_prod hw
  have hG : (fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * K z) = fun z =>
      ρ z.1 * w z.1 * ρ z.2 + ρ z.1 * (ρ z.2 * w z.2) - F z := by
    ext z
    rw [hF]
    ring
  have hGi : Integrable (fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * K z) (μ.prod μ) := by
    rw [hG]
    exact (hA1.add hA2).sub hFi
  refine ⟨hGi, ?_⟩
  have e2 := integral_prod _ hGi
  simp only at e2
  have e3 : ∫ z, (ρ z.1 * w z.1 * ρ z.2 + ρ z.1 * (ρ z.2 * w z.2) - F z) ∂μ.prod μ =
      (∫ x, ρ x * w x ∂μ) * (∫ x, ρ x ∂μ) + (∫ x, ρ x ∂μ) * (∫ x, ρ x * w x ∂μ) -
        ∫ z, F z ∂μ.prod μ := by
    rw [MeasureTheory.integral_sub (f := fun z : ℝ × ℝ => ρ z.1 * w z.1 * ρ z.2 +
      ρ z.1 * (ρ z.2 * w z.2)) (hA1.add hA2) hFi, MeasureTheory.integral_add hA1 hA2,
      integral_prod_mul (fun x => ρ x * w x) ρ, integral_prod_mul ρ (fun x => ρ x * w x)]
  rw [← e2, hG, e3]
  linarith

theorem mul_log_ge {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) : t * log c + t - c ≤ t * log t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [hc.le]
  · have h1 := one_sub_inv_le_log_of_pos (div_pos ht hc)
    rw [log_div ht.ne' hc.ne', inv_div] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 ht.le
    have h3 : t * (1 - c / t) = t - c := by field_simp
    rw [h3] at h2
    linarith

theorem mul_log_le_posLog {t : ℝ} (ht : 0 ≤ t) : t * log t ≤ t * log⁺ t :=
  mul_le_mul_of_nonneg_left (le_max_right _ _) ht

/-- The bound on the right side of the extended form is nonnegative. -/
theorem entropy_nonneg (hN : 0 < N) {ρ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ρ x)
    (hρ : IntegrableOn ρ (Ioc 0 (2 * π))) (hmass : ∫ x in (0 : ℝ)..2 * π, ρ x = N)
    (hlog : IntegrableOn (fun x => ρ x * log (ρ x)) (Ioc 0 (2 * π))) :
    0 ≤ (∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x)) + N * log (4 * π) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hpi := two_pi_pos
  have hc : 0 < (N : ℝ) / (2 * π) := by positivity
  have hρ' : IntervalIntegrable ρ volume 0 (2 * π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).2 hρ
  have h1 : ∫ x in (0 : ℝ)..2 * π, (ρ x * log (N / (2 * π)) + ρ x - N / (2 * π)) ≤
      ∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x) :=
    integral_mono_on hpi.le (((hρ'.mul_const _).add hρ').sub intervalIntegrable_const)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).2 hlog) fun x _ => mul_log_ge (h0 x) hc
  rw [intervalIntegral.integral_sub ((hρ'.mul_const _).add hρ') intervalIntegrable_const,
    intervalIntegral.integral_add (hρ'.mul_const _) hρ', intervalIntegral.integral_mul_const,
    hmass, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ hpi.ne',
    log_div hNp.ne' hpi.ne'] at h1
  have h2 : 0 ≤ N * log (N : ℝ) := mul_nonneg hNp.le (log_nonneg hN')
  have h3 : N * log (2 * π) ≤ N * log (4 * π) :=
    mul_le_mul_of_nonneg_left (log_le_log hpi (by linarith [pi_pos])) hNp.le
  linarith

/-- One-particle integrals under a law with density `r`. -/
theorem sum_integral_marginal {P : Measure (Fin N → ℝ)} {ν : Measure ℝ}
    (hP : ∑ i, P.map (fun x => x i) = ν) {g : ℝ → ℝ} (hg : Measurable g) (hgi : Integrable g ν) :
    (∀ i, Integrable (fun x => g (x i)) P) ∧ ∑ i, ∫ x, g (x i) ∂P = ∫ x, g x ∂ν := by
  subst hP
  have h1 := integrable_finsetSum_measure.1 hgi
  have h2 : ∀ i, Integrable (fun x => g (x i)) P := fun i =>
    (integrable_map_measure hg.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1
      (h1 i (Finset.mem_univ i))
  refine ⟨h2, ?_⟩
  rw [integral_finsetSum_measure h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]

theorem sum_lintegral_marginal {P : Measure (Fin N → ℝ)} {ν : Measure ℝ}
    (hP : ∑ i, P.map (fun x => x i) = ν) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∑ i, ∫⁻ x, g (x i) ∂P = ∫⁻ x, g x ∂ν := by
  subst hP
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_map hg (measurable_pi_apply i)]

/-- The energy of a law, when the pair energy is `w x + w y - K x y`. -/
theorem lintegral_pair_eq {P : Measure (Fin N → ℝ)} {w : ℝ → ℝ}
    {K : ℝ → ℝ → ℝ} (hK : ∀ x y, K x y ≤ w x + w y) (hw : ∀ i, Integrable (fun x : Fin N → ℝ => w (x i)) P)
    (hint : Integrable (fun x : Fin N → ℝ => ∑ i, ∑ j ∈ Finset.univ.erase i, -K (x i) (x j)) P) :
    0 ≤ 2 * (N - 1) * (∑ i, ∫ x, w (x i) ∂P) +
        ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -K (x i) (x j) ∂P ∧
    ∫⁻ x, ∑ i, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (w (x i) + w (x j) - K (x i) (x j)) ∂P =
      ENNReal.ofReal (2 * (N - 1) * (∑ i, ∫ x, w (x i) ∂P) +
        ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -K (x i) (x j) ∂P) := by
  have hcard : ∀ i : Fin N, ((Finset.univ.erase i).card : ℝ) = N - 1 := fun i => by
    have := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact eq_sub_of_add_eq (by exact_mod_cast this)
  have hsum : ∀ x : Fin N → ℝ, ∑ i, ∑ j ∈ Finset.univ.erase i, (w (x i) + w (x j) - K (x i) (x j)) =
      2 * (N - 1) * (∑ i, w (x i)) + ∑ i, ∑ j ∈ Finset.univ.erase i, -K (x i) (x j) := fun x => by
    have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, (w (x i) + w (x j) - K (x i) (x j)) =
        (N - 2) * w (x i) + ∑ j, w (x j) + ∑ j ∈ Finset.univ.erase i, -K (x i) (x j) := fun i => by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
        ← Finset.add_sum_erase Finset.univ (fun j => w (x j)) (Finset.mem_univ i)]
      ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, ← Finset.mul_sum]
    ring
  have h0 : ∀ x : Fin N → ℝ, 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
      (w (x i) + w (x j) - K (x i) (x j)) := fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sub_nonneg.2 (hK _ _)
  have hwi : Integrable (fun x : Fin N → ℝ => 2 * ((N : ℝ) - 1) * ∑ i, w (x i)) P :=
    (integrable_finsetSum _ fun i _ => hw i).const_mul _
  have hi : Integrable (fun x : Fin N → ℝ => ∑ i, ∑ j ∈ Finset.univ.erase i,
      (w (x i) + w (x j) - K (x i) (x j))) P := by
    simp only [hsum]
    exact hwi.add hint
  have e : ∀ x : Fin N → ℝ, ∑ i, ∑ j ∈ Finset.univ.erase i,
      ENNReal.ofReal (w (x i) + w (x j) - K (x i) (x j)) = ENNReal.ofReal
        (∑ i, ∑ j ∈ Finset.univ.erase i, (w (x i) + w (x j) - K (x i) (x j))) := fun x => by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sub_nonneg.2 (hK _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hK _ _)]
  have hI : ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, (w (x i) + w (x j) - K (x i) (x j)) ∂P =
      2 * (N - 1) * (∑ i, ∫ x, w (x i) ∂P) +
        ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -K (x i) (x j) ∂P := by
    simp only [hsum]
    rw [MeasureTheory.integral_add hwi hint, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ => hw i]
  rw [← hI]
  refine ⟨integral_nonneg h0, ?_⟩
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0)]

/-! ### The circle -/

/-- **Theorem L on the circle.**  Let `ρ ≥ 0` be measurable on `(0, 2π]` with `∫ ρ = N ≥ 1` and
`∫ ρ log⁺ ρ < ∞`, and let `P` be any law of `N` points of the circle with one-particle density `ρ`,
almost surely distinct, with finite energy (if the energy is infinite there is nothing to prove).
Then the self-energy of `ρ` is finite and
`E_P ∑_{i ≠ j} -log |2 sin ((x_i - x_j)/2)| - ∬ ρ(x) ρ(y) (-log |2 sin ((x - y)/2)|) dx dy`
is at least `-∫ ρ log ρ - N log (2π)`. -/
theorem theoremL_circle (hN : 0 < N) {ρ : ℝ → ℝ} (hm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hmass : ∫ x in (0 : ℝ)..2 * π, ρ x = N)
    (hent : IntegrableOn (fun x => ρ x * log⁺ (ρ x)) (Ioc 0 (2 * π)))
    (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P]
    (hP : ∑ i, P.map (fun x => x i) =
      (volume.restrict (Ioc 0 (2 * π))).withDensity fun x => ENNReal.ofReal (ρ x))
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j)
    (hint : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      -log |2 * sin ((x i - x j) / 2)|) P) :
    IntegrableOn (fun x => ρ x * log (ρ x)) (Ioc 0 (2 * π)) ∧
    IntegrableOn (fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * log |2 * sin ((z.1 - z.2) / 2)|)
      (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π)) ∧
    -(∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x)) - N * log (2 * π) ≤
      ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |2 * sin ((x i - x j) / 2)| ∂P -
      ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        ρ x * ρ y * -log |2 * sin ((x - y) / 2)| := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := two_pi_pos
  have hρi : IntervalIntegrable ρ volume 0 (2 * π) := by
    refine intervalIntegrable_of_integral_ne_zero ?_
    rw [hmass]
    exact hN'.ne'
  have hρ : IntegrableOn ρ (Ioc 0 (2 * π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).1 hρi
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 (2 * π)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hlog : IntegrableOn (fun x => ρ x * log (ρ x)) (Ioc 0 (2 * π)) := by
    refine integrable_of_le_of_le (g₁ := fun x => ρ x * log 1 + ρ x - 1)
      (g₂ := fun x => ρ x * log⁺ (ρ x)) (hm.mul (measurable_log.comp hm)).aestronglyMeasurable
      (Eventually.of_forall fun x => mul_log_ge (h0 x) one_pos)
      (Eventually.of_forall fun x => mul_log_le_posLog (h0 x)) ?_ hent
    exact ((hρ.mul_const _).add hρ).sub hone
  refine ⟨hlog, ?_⟩
  -- the periodic extension of the density
  set r : ℝ → ℝ := fun x => ρ (toIocMod two_pi_pos 0 x) with hr
  have hrρ : ∀ x ∈ Ioc 0 (2 * π), r x = ρ x := fun x hx => by
    rw [hr]
    simp only
    rw [(toIocMod_eq_self two_pi_pos).2 (by simpa using hx)]
  have hrm : Measurable r := hm.comp measurable_toIocMod
  have hrper : ∀ x, r (x + 2 * π) = r x := fun x => by simp only [hr, toIocMod_add_right]
  have e1 : ∫ x in (0 : ℝ)..2 * π, r x = N := by
    rw [← hmass, intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le]
    exact setIntegral_congr_fun measurableSet_Ioc hrρ
  have e2 : ∫ x in (0 : ℝ)..2 * π, r x * log (r x) = ∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x) := by
    rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by simp only [hrρ x hx]
  have hri : IntegrableOn r (Ioc 0 (2 * π)) :=
    hρ.congr_fun (fun x hx => (hrρ x hx).symm) measurableSet_Ioc
  have hrlog : IntegrableOn (fun x => r x * log (r x)) (Ioc 0 (2 * π)) :=
    hlog.congr_fun (fun x hx => by simp only [hrρ x hx]) measurableSet_Ioc
  have hPd : HasDensity P fun x => ENNReal.ofReal (r x) := by
    intro g hg _
    rw [sum_lintegral_marginal hP hg,
      lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hg]
    exact setLIntegral_congr_fun measurableSet_Ioc fun x hx => by
      simp only [Pi.mul_apply, hrρ x hx]
  -- the energy of the law
  have hmem : ∀ᵐ x ∂P, ∀ i, x i ∈ Ioc 0 (2 * π) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 : (∑ i, P.map (fun x => x i)) (Ioc 0 (2 * π))ᶜ = 0 := by
      rw [hP]
      refine withDensity_absolutelyContinuous _ _ ?_
      rw [Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty]
    rw [_root_.sum_apply, Finset.sum_eq_zero_iff] at h1
    have h2 := h1 i (Finset.mem_univ i)
    rw [Measure.map_apply (measurable_pi_apply i) measurableSet_Ioc.compl] at h2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with x hx
    by_contra hx'
    exact hx hx'
  have hKm : Measurable fun z : ℝ × ℝ => chordLog (z.1 - z.2) :=
    measurable_chordLog.comp (by fun_prop)
  have hKle : ∀ x y : ℝ, chordLog (x - y) ≤ log 2 / 2 + log 2 / 2 := fun x y => by
    linarith [log_two_sub_nonneg (x - y)]
  have habs : ∀ t, log |2 * sin (t / 2)| = chordLog t := fun t => by rw [log_abs, chordLog]
  simp only [habs] at hint ⊢
  obtain ⟨h0E, hlaw⟩ : 0 ≤ N * (N - 1) * log 2 +
        ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -chordLog (x i - x j) ∂P ∧
      lawEnergy P = ENNReal.ofReal (N * (N - 1) * log 2 +
        ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -chordLog (x i - x j) ∂P) := by
    have h1 := lintegral_pair_eq (P := P) (w := fun _ => log 2 / 2)
      (K := fun x y => chordLog (x - y)) hKle
      (fun i => integrable_const _) hint
    have h2 : 2 * ((N : ℝ) - 1) * ∑ _i : Fin N, ∫ _x : Fin N → ℝ, log 2 / 2 ∂P =
        N * (N - 1) * log 2 := by
      simp
      ring
    rw [h2] at h1
    refine ⟨h1.1, ?_⟩
    rw [← h1.2, lawEnergy]
    refine lintegral_congr_ae ?_
    filter_upwards [hne, hmem] with x hx hx'
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have h3 : sin ((x i - x j) / 2) ≠ 0 := by
      intro h4
      have h5 : (x i - x j) / 2 = 0 := by
        refine (sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 h4 <;>
          linarith [(hx' i).1, (hx' i).2, (hx' j).1, (hx' j).2]
      exact hx i j (Finset.ne_of_mem_erase hj).symm (by linarith)
    rw [pairEnergy, ite_eq_right h3, add_halves]
  have key := selfEnergy_le hN hrm (fun x => h0 _) hrper hri e1 hrlog P hPd
    (by rw [hlaw]; exact ENNReal.ofReal_ne_top)
  rw [hlaw, ENNReal.toReal_ofReal h0E, e2] at key
  have hBnn := entropy_nonneg hN h0 hρ hmass hlog
  have key2 := real_form (μ := volume.restrict (Ioc 0 (2 * π))) (w := fun _ => log 2 / 2)
    (K := fun z => chordLog (z.1 - z.2)) hm measurable_const hKm h0 hρ (hρ.mul_const _)
    (fun z => hKle z.1 z.2) (by linarith) (le_trans (le_of_eq ?_) key)
  · refine ⟨?_, ?_⟩
    · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact key2.1
    · have h1 := key2.2
      rw [MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le hpi.le, hmass] at h1
      simp only [← intervalIntegral.integral_of_le hpi.le] at h1
      simp only [mul_neg, intervalIntegral.integral_neg]
      have h2 : log (4 * π) = log 2 + log (2 * π) := by
        rw [← log_mul two_ne_zero hpi.ne']
        ring_nf
      rw [h2] at h1
      nlinarith [h1]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_sin_ne_zero x)]
      with y hy hy'
    simp only [hrρ x hx, hrρ y hy]
    rw [pairEnergy, ite_eq_right hy', add_halves]

end LogGas

#print axioms LogGas.theoremL_circle
