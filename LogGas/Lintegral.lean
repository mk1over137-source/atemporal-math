/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import LogGas.Density

@[expose] public section

/-!
# The inequality for continuous densities in terms of extended nonnegative energies

The pair energy `log 2 - log |2 sin (t / 2)| = -log |sin (t / 2)|` takes values in `[0, ∞]`, with the
value `∞` at coinciding points.  With it no integrability assumption is needed.  Points are read
modulo `2π`.
-/

open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped ENNReal

namespace LogGas

/-- The pair energy `-log |sin (t / 2)|`, with value `∞` if `t` is a multiple of `2π`. -/
noncomputable def pairEnergy (t : ℝ) : ℝ≥0∞ :=
  if sin (t / 2) = 0 then ⊤ else ENNReal.ofReal (log 2 - chordLog t)

variable {N : ℕ}

/-- The energy `E_P ∑_{i ≠ j} -log |sin ((x i - x j) / 2)|` of a law `P` of `N` points. -/
noncomputable def lawEnergy (P : Measure (Fin N → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x, ∑ i, ∑ j ∈ Finset.univ.erase i, pairEnergy (x i - x j) ∂P

/-- The energy `∬ ρ(x) ρ(y) (-log |sin ((x - y) / 2)|) dx dy` of a density. -/
noncomputable def selfEnergy (ρ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in Ioc 0 (2 * π), ∫⁻ y in Ioc 0 (2 * π), ρ x * ρ y * pairEnergy (x - y)

/-- The law `P` of `N` points, read modulo `2π`, has one-particle density `ρ`. -/
def HasDensity (P : Measure (Fin N → ℝ)) (ρ : ℝ → ℝ≥0∞) : Prop :=
  ∀ g : ℝ → ℝ≥0∞, Measurable g → (∀ x, g (x + 2 * π) = g x) →
    ∑ i, ∫⁻ x, g (x i) ∂P = ∫⁻ x in Ioc 0 (2 * π), ρ x * g x

theorem measurable_pairEnergy : Measurable pairEnergy := by
  refine Measurable.ite ?_ measurable_const (measurable_const.sub measurable_chordLog).ennreal_ofReal
  exact measurableSet_eq_fun (by fun_prop) measurable_const

theorem sin_half_add_two_pi (t : ℝ) : sin ((t + 2 * π) / 2) = -sin (t / 2) := by
  rw [add_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), sin_add_pi]

theorem pairEnergy_add_two_pi (t : ℝ) : pairEnergy (t + 2 * π) = pairEnergy t := by
  simp only [pairEnergy, sin_half_add_two_pi, chordLog_add_two_pi, neg_eq_zero]

theorem pairEnergy_neg (t : ℝ) : pairEnergy (-t) = pairEnergy t := by
  simp only [pairEnergy, chordLog_neg, neg_div, sin_neg, neg_eq_zero]

/-! ### Periodic functions -/

theorem setLIntegral_Ioc_periodic {f : ℝ → ℝ≥0∞} (hf : ∀ x, f (x + 2 * π) = f x) (a : ℝ) :
    ∫⁻ x in Ioc a (a + 2 * π), f x = ∫⁻ x in Ioc 0 (2 * π), f x := by
  have hper : Function.Periodic f (2 * π) := hf
  have : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * π)) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have h := (isAddFundamentalDomain_Ioc two_pi_pos a).setLIntegral_eq
    (isAddFundamentalDomain_Ioc two_pi_pos 0) f hper.map_vadd_zmultiples
  rwa [zero_add] at h

theorem setLIntegral_add_right {f : ℝ → ℝ≥0∞} (hf : ∀ x, f (x + 2 * π) = f x) (s : ℝ) :
    ∫⁻ x in Ioc 0 (2 * π), f (x + s) = ∫⁻ x in Ioc 0 (2 * π), f x := by
  rw [← setLIntegral_Ioc_periodic hf s]
  have h := (measurePreserving_add_right (volume : Measure ℝ) s).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight s).measurableEmbedding f (Ioc s (s + 2 * π))
  rw [← h]
  congr 2
  ext x
  simp only [Set.mem_Ioc, Set.mem_preimage]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem measurable_toIocMod : Measurable (toIocMod two_pi_pos (0 : ℝ)) := by
  have h : toIocMod two_pi_pos (0 : ℝ) = fun b => b + ⌊(0 + 2 * π - b) / (2 * π)⌋ * (2 * π) := by
    ext b
    rw [toIocMod, toIocDiv_eq_neg_floor, neg_smul, sub_neg_eq_add, zsmul_eq_mul]
  rw [h]
  fun_prop

theorem periodic_toIocMod {α : Type*} {f : ℝ → α} (hf : ∀ x, f (x + 2 * π) = f x) (x : ℝ) :
    f (toIocMod two_pi_pos 0 x) = f x := by
  have hper : Function.Periodic f (2 * π) := hf
  rw [toIocMod]
  exact hper.sub_zsmul_eq _

theorem periodic_toIocMod_sub {α : Type*} {f : ℝ → α} (hf : ∀ x, f (x + 2 * π) = f x) (x y : ℝ) :
    f (toIocMod two_pi_pos 0 x - toIocMod two_pi_pos 0 y) = f (x - y) := by
  have hper : Function.Periodic f (2 * π) := hf
  have h : toIocMod two_pi_pos 0 x - toIocMod two_pi_pos 0 y =
      x - y - (toIocDiv two_pi_pos 0 x - toIocDiv two_pi_pos 0 y) • (2 * π) := by
    rw [toIocMod, toIocMod, sub_smul]
    ring
  rw [h]
  exact hper.sub_zsmul_eq _

/-! ### Real and extended energies -/

theorem ae_sin_ne_zero (x : ℝ) : ∀ᵐ y : ℝ, sin ((x - y) / 2) ≠ 0 := by
  have h : {y : ℝ | sin ((x - y) / 2) = 0} ⊆ range fun n : ℤ => x - 2 * (n * π) := by
    intro y hy
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hy
    exact ⟨n, by simp only; linarith⟩
  have h2 : volume {y : ℝ | sin ((x - y) / 2) = 0} = 0 :=
    measure_mono_null h ((countable_range _).measure_zero _)
  rw [ae_iff]
  simpa only [not_not] using h2

theorem intervalIntegrable_chordLog (a b : ℝ) : IntervalIntegrable chordLog volume a b := by
  have h : AnalyticOnNhd ℝ (fun t : ℝ => 2 * sin (t / 2)) (uIcc a b) := fun t _ => by fun_prop
  exact h.meromorphicOn.intervalIntegrable_log

theorem log_two_sub_nonneg (t : ℝ) : 0 ≤ log 2 - chordLog t := sub_nonneg.2 (chordLog_le t)

/-- The logarithmic kernel is integrable on the square. -/
theorem integrable_chordLog_sub : Integrable (fun z : ℝ × ℝ => chordLog (z.1 - z.2))
    ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (Ioc 0 (2 * π)))) := by
  have hm : Measurable fun z : ℝ × ℝ => chordLog (z.1 - z.2) := measurable_chordLog.comp (by fun_prop)
  have h1 : ∀ x : ℝ, IntervalIntegrable (fun y => chordLog (x - y)) volume 0 (2 * π) := fun x => by
    have := (intervalIntegrable_chordLog (x - 0) (x - 2 * π)).comp_sub_left x
    simpa using this
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun x =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1 (h1 x), ?_⟩
  have h2 : ∀ x : ℝ, ∫ y in Ioc 0 (2 * π), ‖chordLog (x - y)‖ =
      ∫ y in (0 : ℝ)..2 * π, ‖chordLog y‖ := fun x => by
    rw [← intervalIntegral.integral_of_le two_pi_pos.le,
      intervalIntegral.integral_comp_sub_left (fun y => ‖chordLog y‖) x]
    have hper : Function.Periodic (fun y => ‖chordLog y‖) (2 * π) := fun y => by
      simp only [chordLog_add_two_pi]
    have := hper.intervalIntegral_add_eq (x - 2 * π) 0
    simpa using this
  simp only [h2]
  exact integrable_const _

/-- For a bounded density the extended self-energy is the real one. -/
theorem selfEnergy_ofReal {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) {N : ℕ}
    (hmass : ∫ x in (0 : ℝ)..2 * π, ρ x = N) :
    selfEnergy (fun x => ENNReal.ofReal (ρ x)) = ENNReal.ofReal (N ^ 2 * log 2 -
      ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, ρ x * ρ y * chordLog (x - y)) := by
  set μ := volume.restrict (Ioc 0 (2 * π)) with hμ
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hρ.continuousOn
  have hmem : ∀ᵐ z ∂(μ.prod μ), z ∈ Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π) := by
    rw [hμ, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hb : ∀ᵐ z ∂(μ.prod μ), ‖ρ z.1 * ρ z.2‖ ≤ M * M := by
    filter_upwards [hmem] with z hz
    rw [norm_mul]
    have h1 := hM z.1 (Ioc_subset_Icc_self hz.1)
    exact mul_le_mul h1 (hM z.2 (Ioc_subset_Icc_self hz.2)) (norm_nonneg _)
      ((norm_nonneg _).trans h1)
  have hrm : Continuous fun z : ℝ × ℝ => ρ z.1 * ρ z.2 := by fun_prop
  have i1 : Integrable (fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * chordLog (z.1 - z.2)) (μ.prod μ) :=
    integrable_chordLog_sub.bdd_mul hrm.aestronglyMeasurable hb
  have i2 : Integrable (fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * log 2) (μ.prod μ) :=
    (integrable_const (log 2)).bdd_mul hrm.aestronglyMeasurable hb
  have hKm : Measurable fun z : ℝ × ℝ => pairEnergy (z.1 - z.2) :=
    measurable_pairEnergy.comp (by fun_prop)
  have e1 : selfEnergy (fun x => ENNReal.ofReal (ρ x)) =
      ∫⁻ z, ENNReal.ofReal (ρ z.1 * ρ z.2 * log 2 - ρ z.1 * ρ z.2 * chordLog (z.1 - z.2))
        ∂(μ.prod μ) := by
    have hm2 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.1 * ρ z.2 * log 2 -
        ρ z.1 * ρ z.2 * chordLog (z.1 - z.2)) :=
      ((hrm.measurable.mul_const _).sub (hrm.measurable.mul
        (measurable_chordLog.comp (by fun_prop)))).ennreal_ofReal
    rw [lintegral_prod _ hm2.aemeasurable, selfEnergy]
    refine lintegral_congr fun x => lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_sin_ne_zero x)] with y hy
    rw [pairEnergy, ite_eq_right hy, ← ENNReal.ofReal_mul (hpos x).le,
      ← ENNReal.ofReal_mul (mul_pos (hpos x) (hpos y)).le, mul_sub]
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal (f := fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * log 2 -
    ρ z.1 * ρ z.2 * chordLog (z.1 - z.2)) (i2.sub i1) (Eventually.of_forall fun z => by
    rw [Pi.zero_apply]
    change 0 ≤ ρ z.1 * ρ z.2 * log 2 - ρ z.1 * ρ z.2 * chordLog (z.1 - z.2)
    rw [← mul_sub]
    exact mul_nonneg (mul_pos (hpos _) (hpos _)).le (log_two_sub_nonneg _))]
  congr 1
  rw [integral_sub i2 i1, MeasureTheory.integral_mul_const]
  have e2 : ∫ z, ρ z.1 * ρ z.2 ∂(μ.prod μ) = N ^ 2 := by
    rw [integral_prod_mul (fun x => ρ x) (fun x => ρ x), hμ,
      ← intervalIntegral.integral_of_le two_pi_pos.le, hmass, sq]
  rw [e2, integral_prod _ i1]
  simp only [hμ, intervalIntegral.integral_of_le two_pi_pos.le]

/-- If the extended energy of a law is finite, then the points are distinct modulo `2π`, and the
energy is the integral of the real energy. -/
theorem lawEnergy_real {P : Measure (Fin N → ℝ)} (hfin : lawEnergy P ≠ ⊤) :
    (∀ᵐ x ∂P, ∀ i j, i ≠ j → sin ((x i - x j) / 2) ≠ 0) ∧
    Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, (log 2 - chordLog (x i - x j))) P ∧
    (lawEnergy P).toReal =
      ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, (log 2 - chordLog (x i - x j)) ∂P := by
  have hKm : ∀ i j : Fin N, Measurable fun x : Fin N → ℝ => pairEnergy (x i - x j) := fun i j =>
    measurable_pairEnergy.comp (by fun_prop)
  have hm : Measurable fun x : Fin N → ℝ =>
      ∑ i, ∑ j ∈ Finset.univ.erase i, pairEnergy (x i - x j) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hKm i j
  have hm2 : Measurable fun x : Fin N → ℝ =>
      ∑ i, ∑ j ∈ Finset.univ.erase i, (log 2 - chordLog (x i - x j)) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      measurable_const.sub (measurable_chordLog.comp (by fun_prop))
  have hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → sin ((x i - x j) / 2) ≠ 0 := by
    filter_upwards [ae_lt_top hm hfin] with x hx i j hij h0
    have h1 := (ENNReal.sum_lt_top.1 ((ENNReal.sum_lt_top.1 hx) i (Finset.mem_univ i))) j
      (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
    rw [pairEnergy, ite_eq_left h0] at h1
    exact lt_irrefl _ h1
  have h0 : ∀ x : Fin N → ℝ, 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
      (log 2 - chordLog (x i - x j)) := fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => log_two_sub_nonneg _
  have e : lawEnergy P = ∫⁻ x, ENNReal.ofReal (∑ i, ∑ j ∈ Finset.univ.erase i,
      (log 2 - chordLog (x i - x j))) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hne] with x hx
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => log_two_sub_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => log_two_sub_nonneg _]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [pairEnergy, ite_eq_right (hx i j (Finset.ne_of_mem_erase hj).symm)]
  refine ⟨hne, ⟨hm2.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0), ← e]
    exact hfin.lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm2.aestronglyMeasurable, e]

theorem sum_erase_sub_const (G : Fin N → Fin N → ℝ) (c : ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, (G i j - c) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, G i j - N * (N - 1) * c := by
  have hcard : ∀ i : Fin N, ((Finset.univ.erase i).card : ℝ) = N - 1 := fun i => by
    have := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact eq_sub_of_add_eq (by exact_mod_cast this)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- Theorem L for a continuous positive density, in extended form, for a law of `N` points that are
read modulo `2π`. -/
theorem selfEnergy_le_of_continuous (hN : 0 < N) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hpos : ∀ x, 0 < ρ x) (hper : ∀ x, ρ (x + 2 * π) = ρ x)
    (hmass : ∫ x in (0 : ℝ)..2 * π, ρ x = N) (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P]
    (hP : HasDensity P fun x => ENNReal.ofReal (ρ x)) (hfin : lawEnergy P ≠ ⊤) :
    selfEnergy (fun x => ENNReal.ofReal (ρ x)) ≤ ENNReal.ofReal ((lawEnergy P).toReal +
      (∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x)) + N * log (4 * π)) := by
  obtain ⟨hne, hint, hE⟩ := lawEnergy_real hfin
  -- move the points to `(0, 2π]`
  set f : (Fin N → ℝ) → Fin N → ℝ := fun x i => toIocMod two_pi_pos 0 (x i) with hf
  have hfm : Measurable f := measurable_pi_iff.2 fun i =>
    measurable_toIocMod.comp (measurable_pi_apply i)
  set P' := P.map f with hP'
  have hprob : IsProbabilityMeasure P' := (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).2 inferInstance
  have hP'd : ∑ i, P'.map (fun x => x i) = (volume.restrict (Ioc 0 (2 * π))).withDensity
      (fun x => ENNReal.ofReal (ρ x)) := by
    ext s hs
    have hg : Measurable fun x => s.indicator (fun _ => (1 : ℝ≥0∞)) (toIocMod two_pi_pos 0 x) :=
      (measurable_const.indicator hs).comp measurable_toIocMod
    have key := hP _ hg fun x => by rw [toIocMod_add_right]
    rw [_root_.sum_apply, withDensity_apply _ hs]
    have e1 : ∀ i, (P'.map fun x => x i) s =
        ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (toIocMod two_pi_pos 0 (x i)) ∂P := fun i => by
      rw [hP', Measure.map_map (measurable_pi_apply i) hfm,
        Measure.map_apply ((measurable_pi_apply i).comp hfm) hs, ← lintegral_indicator_one
          (((measurable_pi_apply i).comp hfm) hs)]
      rfl
    simp only [e1]
    rw [key, ← lintegral_indicator hs]
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx' : toIocMod two_pi_pos 0 x = x := (toIocMod_eq_self two_pi_pos).2 (by simpa using hx)
    simp only [hx']
    by_cases hxs : x ∈ s <;> simp [hxs]
  have hsum : ∀ x : Fin N → ℝ, ∑ i, ∑ j ∈ Finset.univ.erase i,
      -log |2 * sin ((f x i - f x j) / 2)| = ∑ i, ∑ j ∈ Finset.univ.erase i,
        (log 2 - chordLog (x i - x j)) - N * (N - 1) * log 2 := fun x => by
    have e1 : ∀ i j, -log |2 * sin ((f x i - f x j) / 2)| =
        (log 2 - chordLog (x i - x j)) - log 2 := fun i j => by
      rw [log_abs]
      have := periodic_toIocMod_sub chordLog_add_two_pi (x i) (x j)
      rw [chordLog] at this
      rw [hf, this]
      ring
    simp only [e1]
    exact sum_erase_sub_const (fun i j => log 2 - chordLog (x i - x j)) _
  have hWm : Measurable fun x : Fin N → ℝ => ∑ i, ∑ j ∈ Finset.univ.erase i,
      -log |2 * sin ((x i - x j) / 2)| :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => by fun_prop
  have hne' : ∀ᵐ x ∂P', ∀ i j, i ≠ j → x i ≠ x j := by
    refine (ae_map_iff hfm.aemeasurable ?_).2 ?_
    · simp only [ofPred_forall]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    · filter_upwards [hne] with x hx i j hij h1
      have h2 := periodic_toIocMod_sub (f := fun t => |sin (t / 2)|) (fun t => by
        rw [sin_half_add_two_pi, abs_neg]) (x i) (x j)
      have h3 : toIocMod two_pi_pos 0 (x i) - toIocMod two_pi_pos 0 (x j) = 0 := sub_eq_zero.2 h1
      simp only [h3, zero_div, sin_zero, abs_zero] at h2
      exact hx i j hij (abs_eq_zero.1 h2.symm)
  have hint' : Integrable (fun x : Fin N → ℝ => ∑ i, ∑ j ∈ Finset.univ.erase i,
      -log |2 * sin ((x i - x j) / 2)|) P' := by
    rw [hP', integrable_map_measure hWm.aestronglyMeasurable hfm.aemeasurable]
    refine (hint.sub (integrable_const (N * (N - 1) * log 2))).congr
      (Eventually.of_forall fun x => (hsum x).symm)
  have key := theoremL_circle_of_continuous hN hρ hpos hper hmass P' hP'd hne' hint'
  have e2 : ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |2 * sin ((x i - x j) / 2)| ∂P' =
      (lawEnergy P).toReal - N * (N - 1) * log 2 := by
    rw [hP', integral_map hfm.aemeasurable hWm.aestronglyMeasurable, hE]
    simp only [hsum]
    rw [integral_sub hint (integrable_const _)]
    simp
  have e3 : ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
      ρ x * ρ y * -log |2 * sin ((x - y) / 2)| =
      -∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, ρ x * ρ y * chordLog (x - y) := by
    simp only [log_abs, mul_neg, intervalIntegral.integral_neg]
    rfl
  rw [selfEnergy_ofReal hρ hpos hmass]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [e2, e3] at key
  have e4 : log (4 * π) = log 2 + log (2 * π) := by
    rw [← log_mul two_ne_zero (by positivity)]
    ring_nf
  rw [e4]
  linarith

end LogGas

#print axioms LogGas.selfEnergy_le_of_continuous
