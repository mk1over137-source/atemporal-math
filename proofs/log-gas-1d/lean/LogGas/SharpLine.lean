import LogGas.Sharp

/-!
# The constant in Theorem L on the line is sharp, and the case `N = 1`

Equality holds for the density `N / (π (1 + x ^ 2))` and the image of the equally spaced points under
`θ ↦ tan (θ / 2)`.  For `N = 1` Theorem L is the sharp logarithmic Hardy-Littlewood-Sobolev
inequality on the line.
-/

open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped ENNReal

namespace LogGas

variable {N : ℕ}

/-! ### The case `N = 1` -/

/-- The sharp logarithmic Hardy-Littlewood-Sobolev inequality on the line (Theorem L for `N = 1`). -/
theorem log_HLS_line {ρ : ℝ → ℝ} (hm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (hmass : ∫ x, ρ x = 1)
    (hmom : Integrable fun x => ρ x * log (1 + |x|))
    (hent : Integrable fun x => ρ x * log⁺ (ρ x)) :
    -log (2 * π) ≤ (∫ x, ρ x * log (ρ x)) + ∫ x, ∫ y, ρ x * ρ y * log |x - y| := by
  have hρ : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hmass]; exact one_ne_zero)
  set ν := (volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ρ x) with hν
  have hνp : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ (Eventually.of_forall h0), hmass,
      ENNReal.ofReal_one]⟩
  have hf : Measurable fun (x : ℝ) (_ : Fin 1) => x := measurable_pi_iff.2 fun _ => measurable_id
  have hprob : IsProbabilityMeasure (ν.map fun (x : ℝ) (_ : Fin 1) => x) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hs : ∀ i : Fin 1, Finset.univ.erase i = ∅ := fun i => by
    ext j
    simp [Subsingleton.elim j i]
  have h := (theoremL_line one_pos hm h0 (by rw [hmass, Nat.cast_one]) hmom hent
    (ν.map fun (x : ℝ) (_ : Fin 1) => x) (by
      rw [Fin.sum_univ_one, Measure.map_map (measurable_pi_apply 0) hf]
      exact Measure.map_id)
    (Eventually.of_forall fun x i j hij => absurd (Subsingleton.elim i j) hij)
    (by simp only [hs, Finset.sum_empty, Finset.sum_const_zero]; exact integrable_zero _ _ _)).2.2
  simp only [hs, Finset.sum_empty, Finset.sum_const_zero, MeasureTheory.integral_zero, mul_neg,
    MeasureTheory.integral_neg, Nat.cast_one, one_mul] at h
  linarith

/-! ### The Cauchy density -/

/-- The density `N / (π (1 + x ^ 2))`. -/
noncomputable def cauchyDensity (N : ℕ) (x : ℝ) : ℝ := N / (π * (1 + x ^ 2))

/-- The image of the equally spaced points under `θ ↦ tan (θ / 2)`. -/
noncomputable def cauchyLaw (N : ℕ) : Measure (Fin N → ℝ) :=
  (latticeLaw N).map fun x i => tan (x i / 2)

theorem measurable_tan_half : Measurable fun t : ℝ => tan (t / 2) := by
  simp only [tan_eq_sin_div_cos]
  fun_prop

theorem measurable_tan_map : Measurable fun (x : Fin N → ℝ) (i : Fin N) => tan (x i / 2) :=
  measurable_pi_iff.2 fun i => measurable_tan_half.comp (measurable_pi_apply i)

instance : IsProbabilityMeasure (cauchyLaw N) :=
  (Measure.isProbabilityMeasure_map_iff measurable_tan_map.aemeasurable).2 inferInstance

theorem tan_half_cayley (x : ℝ) : tan (cayley x / 2) = x := by
  rw [cayley, mul_div_cancel_left₀ _ two_ne_zero, tan_arctan]

theorem tan_half_periodic (t : ℝ) : tan ((t + 2 * π) / 2) = tan (t / 2) := by
  rw [show (t + 2 * π) / 2 = t / 2 + π by ring, tan_add_pi]

theorem cauchyDensity_eq (x : ℝ) : cauchyDensity N x = 2 / (1 + x ^ 2) * (N / (2 * π)) := by
  have := (one_add_sq_pos x).ne'
  have := pi_ne_zero
  rw [cauchyDensity]
  field_simp

theorem measurable_cauchyDensity : Measurable (cauchyDensity N) := by
  unfold cauchyDensity
  fun_prop

theorem cauchyDensity_nonneg (x : ℝ) : 0 ≤ cauchyDensity N x := by
  unfold cauchyDensity
  positivity

theorem integrable_cauchyDensity : Integrable (cauchyDensity N) := by
  refine (integrable_inv_one_add_sq.const_mul (N / π)).congr (Eventually.of_forall fun x => ?_)
  simp only [cauchyDensity]
  rw [div_mul_eq_div_div, div_eq_mul_inv (N / π : ℝ)]

theorem integral_cauchyDensity : ∫ x, cauchyDensity N x = N := by
  have h : ∀ x, cauchyDensity N x = N / π * (1 + x ^ 2)⁻¹ := fun x => by
    rw [cauchyDensity, div_mul_eq_div_div, div_eq_mul_inv (N / π : ℝ)]
  simp only [h]
  rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq, div_mul_cancel₀ _ pi_ne_zero]

theorem bodyLog_tan (s : ℝ) : bodyLog (tan s) = -log (cos s) := by
  by_cases h : cos s = 0
  · rw [tan_eq_sin_div_cos, h, div_zero, bodyLog]
    simp
  · rw [bodyLog, ← inv_inv (1 + tan s ^ 2), inv_one_add_tan_sq h, log_inv, log_pow]
    push_cast
    ring

theorem integrable_cauchy_bodyLog : Integrable fun x => cauchyDensity N x * bodyLog x := by
  have h1 : IntegrableOn (fun t => N / (2 * π) * bodyLog (tan (t / 2))) (Ioc 0 (2 * π)) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1 ?_
    refine IntervalIntegrable.const_mul ?_ _
    simp only [bodyLog_tan]
    refine IntervalIntegrable.neg ?_
    have h2 := (intervalIntegrable_log_cos (a := 0) (b := π)).comp_mul_left (c := 1 / 2)
    rw [zero_div, show π / (1 / 2) = 2 * π by ring] at h2
    refine h2.congr fun t _ => ?_
    simp only [one_div, inv_mul_eq_div]
    rfl
  rw [integrableOn_cayley fun t => by rw [tan_half_periodic]] at h1
  refine h1.congr (Eventually.of_forall fun x => ?_)
  simp only [tan_half_cayley, cauchyDensity_eq]
  ring

theorem cauchy_mul_log (hN : 0 < N) (x : ℝ) : cauchyDensity N x * log (cauchyDensity N x) =
    cauchyDensity N x * log (N / π) - 2 * (cauchyDensity N x * bodyLog x) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := one_add_sq_pos x
  have h2 : log (cauchyDensity N x) = log (N / π) - 2 * bodyLog x := by
    rw [cauchyDensity, div_mul_eq_div_div, log_div (div_pos hN' pi_pos).ne' h1.ne', bodyLog]
    ring
  rw [h2]
  ring

theorem integrable_cauchy_log (hN : 0 < N) :
    Integrable fun x => cauchyDensity N x * log (cauchyDensity N x) := by
  simp only [cauchy_mul_log hN]
  exact (integrable_cauchyDensity.mul_const _).sub (integrable_cauchy_bodyLog.const_mul 2)

theorem integral_cauchy_log (hN : 0 < N) : ∫ x, cauchyDensity N x * log (cauchyDensity N x) =
    N * log (N / π) - 2 * ∫ x, cauchyDensity N x * bodyLog x := by
  simp only [cauchy_mul_log hN]
  rw [MeasureTheory.integral_sub (integrable_cauchyDensity.mul_const _)
    (integrable_cauchy_bodyLog.const_mul 2), MeasureTheory.integral_mul_const,
    MeasureTheory.integral_const_mul, integral_cauchyDensity]

theorem integrable_cauchy_posLog (hN : 0 < N) :
    Integrable fun x => cauchyDensity N x * log⁺ (cauchyDensity N x) := by
  refine (integrable_cauchy_log hN).norm.mono' (measurable_cauchyDensity.mul
    (measurable_const.max (measurable_log.comp measurable_cauchyDensity))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_of_nonneg posLog_nonneg, norm_eq_abs]
  exact max_le (abs_nonneg _) (le_abs_self _)

theorem integrable_cauchy_moment : Integrable fun x => cauchyDensity N x * log (1 + |x|) := by
  refine ((integrable_cauchy_bodyLog (N := N)).add
    ((integrable_cauchyDensity (N := N)).mul_const (log 2 / 2))).mono'
    (measurable_cauchyDensity.mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 : 0 ≤ log (1 + |x|) := log_nonneg (by linarith [abs_nonneg x])
  rw [norm_of_nonneg (mul_nonneg (cauchyDensity_nonneg x) h1), Pi.add_apply, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (cauchyDensity_nonneg x)
  have h2 : (1 + |x|) ^ 2 ≤ (1 + x ^ 2) * 2 := by nlinarith [sq_abs x, sq_nonneg (1 - |x|)]
  have h3 := log_le_log (by positivity) h2
  rw [log_pow, log_mul (one_add_sq_pos x).ne' two_ne_zero] at h3
  push_cast at h3
  rw [bodyLog]
  linarith

theorem cauchy_marginal (hN : 0 < N) : ∑ i, (cauchyLaw N).map (fun x => x i) =
    volume.withDensity fun x => ENNReal.ofReal (cauchyDensity N x) := by
  refine measure_ext_lintegral fun g hg => ?_
  have h1 : ∀ i, ∫⁻ x, g (x i) ∂cauchyLaw N =
      ∫⁻ x, (fun t => g (tan (t / 2))) (x i) ∂latticeLaw N := fun i => by
    have h2 : Measurable fun x : Fin N → ℝ => g (x i) := hg.comp (measurable_pi_apply i)
    rw [cauchyLaw, lintegral_map h2 measurable_tan_map]
  have h3 : Measurable fun t : ℝ => g (tan (t / 2)) := hg.comp measurable_tan_half
  rw [← sum_lintegral_marginal rfl hg]
  simp only [h1]
  rw [sum_lintegral_lattice (g := fun t => g (tan (t / 2))) hN h3,
    lintegral_withDensity_eq_lintegral_mul _ measurable_cauchyDensity.ennreal_ofReal hg,
    lintegral_cayley fun t => by rw [tan_half_periodic]]
  refine lintegral_congr fun x => ?_
  rw [tan_half_cayley, ← mul_assoc, ← ENNReal.ofReal_mul (div_pos two_pos (one_add_sq_pos x)).le,
    ← cauchyDensity_eq]
  rfl

/-! ### The energy of the extremal law -/

theorem cayley_tan_half {t : ℝ} (h1 : t ∈ Ioc 0 (2 * π)) (h2 : t ≠ π) :
    cayley (tan (t / 2)) = t ∨ cayley (tan (t / 2)) = t - 2 * π := by
  rcases lt_or_gt_of_ne h2 with h | h
  · left
    rw [cayley, arctan_tan (by linarith [h1.1, pi_pos]) (by linarith)]
    ring
  · right
    have h3 : tan (t / 2) = tan (t / 2 - π) := by
      rw [← tan_add_pi (t / 2 - π), sub_add_cancel]
    rw [cayley, h3, arctan_tan (by linarith) (by linarith [h1.2, pi_pos])]
    ring

theorem tan_pair {s t : ℝ} (hs : s ∈ Ioc 0 (2 * π)) (ht : t ∈ Ioc 0 (2 * π)) (hs' : s ≠ π)
    (ht' : t ≠ π) (hst : s ≠ t) : tan (s / 2) ≠ tan (t / 2) ∧
    bodyLog (tan (s / 2)) + bodyLog (tan (t / 2)) - log |tan (s / 2) - tan (t / 2)| =
      log 2 - chordLog (s - t) := by
  have hper := chordLog_add_two_pi
  have h1 : chordLog (cayley (tan (s / 2)) - cayley (tan (t / 2))) = chordLog (s - t) := by
    rcases cayley_tan_half hs hs' with h | h <;> rcases cayley_tan_half ht ht' with h' | h' <;>
      rw [h, h']
    · rw [show s - (t - 2 * π) = s - t + 2 * π by ring, hper]
    · rw [← hper (s - 2 * π - t)]
      ring_nf
    · ring_nf
  have h2 : tan (s / 2) ≠ tan (t / 2) := by
    intro h
    rcases cayley_tan_half hs hs' with h3 | h3 <;> rcases cayley_tan_half ht ht' with h4 | h4 <;>
      rw [h, h4] at h3
    · exact hst h3.symm
    · linarith [hs.1, ht.2]
    · linarith [ht.1, hs.2]
    · exact hst (by linarith)
  refine ⟨h2, ?_⟩
  rw [← h1, chordLog_cayley_sub h2]
  ring

theorem sum_pair_body (w : Fin N → ℝ) (K : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, (w i + w j - K i j) =
      2 * (N - 1) * (∑ i, w i) + ∑ i, ∑ j ∈ Finset.univ.erase i, -K i j := by
  have hcard : ∀ i : Fin N, ((Finset.univ.erase i).card : ℝ) = N - 1 := fun i => by
    have := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact eq_sub_of_add_eq (by exact_mod_cast this)
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, (w i + w j - K i j) =
      (N - 2) * w i + ∑ j, w j + ∑ j ∈ Finset.univ.erase i, -K i j := fun i => by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
    ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum]
  ring

/-- Almost surely the points are distinct, and the energy differs from that of the equally spaced
points by one-body terms. -/
theorem cauchyLaw_energy (hN : 0 < N) : ∀ᵐ x ∂cauchyLaw N, (∀ i j, i ≠ j → x i ≠ x j) ∧
    ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| =
      N * (N - 1) * log 2 - N * log N - 2 * (N - 1) * ∑ i, bodyLog (x i) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < 2 * π / N := div_pos two_pi_pos hN'
  have hmeas : MeasurableSet {x : Fin N → ℝ | (∀ i j, i ≠ j → x i ≠ x j) ∧
      ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| =
        N * (N - 1) * log 2 - N * log N - 2 * (N - 1) * ∑ i, bodyLog (x i)} := by
    have h1 : MeasurableSet {x : Fin N → ℝ | ∀ i j, i ≠ j → x i ≠ x j} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    have h2 : Measurable fun x : Fin N → ℝ => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| :=
      Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => by fun_prop
    have h4 : Measurable fun x : Fin N → ℝ => ∑ i, bodyLog (x i) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_bodyLog.comp (measurable_pi_apply i)
    have h3 : Measurable fun x : Fin N → ℝ =>
        N * (N - 1) * log 2 - N * log N - 2 * (N - 1) * ∑ i, bodyLog (x i) :=
      measurable_const.sub (measurable_const.mul h4)
    exact h1.inter (measurableSet_eq_fun h2 h3)
  rw [cauchyLaw, latticeLaw, Measure.map_map measurable_tan_map measurable_latticePoint]
  refine (ae_map_iff (measurable_tan_map.comp measurable_latticePoint).aemeasurable hmeas).2 ?_
  have hne : ∀ᵐ t : ℝ, ∀ i : Fin N, latticePoint N t i ≠ π := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [Measure.ae_ne volume (N / 2 - i : ℝ)] with t ht h
    refine ht ?_
    unfold latticePoint at h
    have := pi_ne_zero
    field_simp at h
    linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hne
  have hmem : ∀ i, latticePoint N t i ∈ Ioc 0 (2 * π) := fun i => by
    have h1 : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    refine ⟨mul_pos hc (by linarith [ht.1]), ?_⟩
    have h3 := mul_le_mul_of_nonneg_left (show t + i ≤ N by linarith [ht.2]) hc.le
    rwa [div_mul_cancel₀ _ hN'.ne'] at h3
  have key : ∀ i j, i ≠ j → _ := fun i j hij =>
    tan_pair (hmem i) (hmem j) (hne i) (hne j) (latticePoint_ne t hij)
  refine ⟨fun i j hij => (key i j hij).1, ?_⟩
  simp only [Function.comp_apply]
  have h1 := sum_pair_body (fun i => bodyLog (tan (latticePoint N t i / 2)))
    fun i j => log |tan (latticePoint N t i / 2) - tan (latticePoint N t j / 2)|
  have h2 : ∑ i, ∑ j ∈ Finset.univ.erase i, (bodyLog (tan (latticePoint N t i / 2)) +
      bodyLog (tan (latticePoint N t j / 2)) -
      log |tan (latticePoint N t i / 2) - tan (latticePoint N t j / 2)|) =
      N * (N - 1) * log 2 - N * log N := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      (key i j (Finset.ne_of_mem_erase hj).symm).2]
    have h3 := sum_pair_body (fun _ : Fin N => log 2 / 2)
      fun i j => chordLog (latticePoint N t i - latticePoint N t j)
    simp only [add_halves, Finset.sum_neg_distrib, lattice_energy, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    rw [h3]
    ring
  linarith

theorem integral_cauchy_log_sub (x : ℝ) :
    ∫ y, cauchyDensity N y * log |x - y| =
      N * bodyLog x + (∫ y, cauchyDensity N y * bodyLog y) - N * log 2 := by
  have hg : ∀ t, N / (2 * π) * chordLog (cayley x - (t + 2 * π)) =
      N / (2 * π) * chordLog (cayley x - t) := fun t => by
    rw [← chordLog_add_two_pi (cayley x - (t + 2 * π))]
    ring_nf
  have h1 : ∫ y, 2 / (1 + y ^ 2) * (N / (2 * π) * chordLog (cayley x - cayley y)) = 0 := by
    rw [← integral_cayley (g := fun t => N / (2 * π) * chordLog (cayley x - t)) hg,
      intervalIntegral.integral_const_mul, integral_chordLog_sub, mul_zero]
  have h2 : Integrable fun y => 2 / (1 + y ^ 2) * (N / (2 * π) * chordLog (cayley x - cayley y)) := by
    refine (integrableOn_cayley (g := fun t => N / (2 * π) * chordLog (cayley x - t)) hg).1 ?_
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1 ?_
    have h3 := (intervalIntegrable_chordLog (cayley x - 0) (cayley x - 2 * π)).comp_sub_left (cayley x)
    simp only [sub_sub_cancel] at h3
    exact h3.const_mul _
  have h4 : (fun y => cauchyDensity N y * log |x - y|) =ᵐ[volume] fun y =>
      2 / (1 + y ^ 2) * (N / (2 * π) * chordLog (cayley x - cayley y)) +
        (cauchyDensity N y * (bodyLog x - log 2) + cauchyDensity N y * bodyLog y) := by
    filter_upwards [Measure.ae_ne volume x] with y hy
    rw [← mul_assoc, ← cauchyDensity_eq, chordLog_cayley_sub hy.symm]
    ring
  have h5 : Integrable fun y => cauchyDensity N y * (bodyLog x - log 2) :=
    integrable_cauchyDensity.mul_const _
  have h6 : Integrable fun y => cauchyDensity N y * (bodyLog x - log 2) +
    cauchyDensity N y * bodyLog y := h5.add integrable_cauchy_bodyLog
  rw [integral_congr_ae h4, MeasureTheory.integral_add h2 h6,
    MeasureTheory.integral_add h5 integrable_cauchy_bodyLog, h1,
    MeasureTheory.integral_mul_const, integral_cauchyDensity]
  ring

/-- **Theorem L on the line is sharp for every `N ≥ 1`**: the density `N / (π (1 + x ^ 2))` and the
law `cauchyLaw N` satisfy all hypotheses of `theoremL_line`, and give equality. -/
theorem theoremL_line_sharp (hN : 0 < N) :
    ((Measurable (cauchyDensity N) ∧ (∀ x, 0 ≤ cauchyDensity N x) ∧ ∫ x, cauchyDensity N x = N) ∧
      Integrable (fun x => cauchyDensity N x * log (1 + |x|)) ∧
      Integrable fun x => cauchyDensity N x * log⁺ (cauchyDensity N x)) ∧
    (∑ i, (cauchyLaw N).map (fun x => x i) =
        volume.withDensity (fun x => ENNReal.ofReal (cauchyDensity N x)) ∧
      (∀ᵐ x ∂cauchyLaw N, ∀ i j, i ≠ j → x i ≠ x j) ∧
      Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j|) (cauchyLaw N)) ∧
    -(∫ x, cauchyDensity N x * log (cauchyDensity N x)) - N * log (2 * π) =
      ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |x i - x j| ∂cauchyLaw N -
      ∫ x, ∫ y, cauchyDensity N x * cauchyDensity N y * -log |x - y| := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hbody' : Integrable bodyLog
      (volume.withDensity fun x => ENNReal.ofReal (cauchyDensity N x)) := by
    rw [integrable_withDensity_iff measurable_cauchyDensity.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine (integrable_cauchy_bodyLog (N := N)).congr (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (cauchyDensity_nonneg x)]
    ring
  obtain ⟨hwi, hwsum⟩ := sum_integral_marginal (cauchy_marginal hN) measurable_bodyLog hbody'
  have hwval : ∫ x, bodyLog x ∂(volume.withDensity fun x => ENNReal.ofReal (cauchyDensity N x)) =
      ∫ x, cauchyDensity N x * bodyLog x := by
    rw [integral_withDensity_eq_integral_toReal_smul measurable_cauchyDensity.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (cauchyDensity_nonneg _), smul_eq_mul]
  rw [hwval] at hwsum
  have hae := cauchyLaw_energy hN
  have hsi : Integrable (fun x : Fin N → ℝ => ∑ i, bodyLog (x i)) (cauchyLaw N) :=
    integrable_finsetSum _ fun i _ => hwi i
  have hae2 := hae.mono fun x hx => hx.2
  refine ⟨⟨⟨measurable_cauchyDensity, cauchyDensity_nonneg, integral_cauchyDensity⟩,
    integrable_cauchy_moment, integrable_cauchy_posLog hN⟩, ⟨cauchy_marginal hN,
    hae.mono fun x hx => hx.1, ?_⟩, ?_⟩
  · exact ((integrable_const _).sub (hsi.const_mul _)).congr (EventuallyEq.symm hae2)
  · rw [integral_congr_ae hae2, MeasureTheory.integral_sub (integrable_const _) (hsi.const_mul _),
      MeasureTheory.integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ => hwi i, hwsum, integral_cauchy_log hN]
    have h1 : ∀ x, ∫ y, cauchyDensity N x * cauchyDensity N y * -log |x - y| =
        cauchyDensity N x * (N * log 2 - ∫ y, cauchyDensity N y * bodyLog y) -
          N * (cauchyDensity N x * bodyLog x) := fun x => by
      simp only [mul_neg, mul_assoc]
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul, integral_cauchy_log_sub]
      ring
    simp only [h1]
    rw [MeasureTheory.integral_sub (integrable_cauchyDensity.mul_const _)
      (integrable_cauchy_bodyLog.const_mul _), MeasureTheory.integral_mul_const,
      MeasureTheory.integral_const_mul, integral_cauchyDensity, log_div hN'.ne' pi_ne_zero,
      log_mul two_ne_zero pi_ne_zero]
    ring

end LogGas

#print axioms LogGas.log_HLS_line
#print axioms LogGas.theoremL_line_sharp
