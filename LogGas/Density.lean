/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import LogGas.CircleLaw

@[expose] public section

/-!
# The sharp inequality for continuous positive densities on the circle, in terms of the density
-/

open Set Filter Topology Real MeasureTheory intervalIntegral

namespace LogGas

variable {N : ℕ} {ρ : ℝ → ℝ}

/-- A continuous positive periodic density of mass `N` has an inverse distribution function `X`, with
`X 0 = 0`, and `X` pushes Lebesgue measure on `(0, N]` to `ρ dx` on `(0, 2π]`. -/
theorem exists_inverseCDF (hN : 0 < N) (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (hper : ∀ x, ρ (x + 2 * π) = ρ x) (hmass : ∫ x in (0 : ℝ)..2 * π, ρ x = N) :
    ∃ X : ℝ → ℝ, IsInverseCDF N X (fun p => 1 / ρ (X p)) ∧ X 0 = 0 ∧
      (volume.restrict (Ioc (0 : ℝ) N)).map X =
        (volume.restrict (Ioc 0 (2 * π))).withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, ρ t with hF
  have hFd : ∀ x, HasDerivAt F (ρ x) x := fun x =>
    integral_hasDerivAt_right (hρ.intervalIntegrable _ _)
      (hρ.stronglyMeasurableAtFilter _ _) hρ.continuousAt
  have hFm : StrictMono F := strictMono_of_hasDerivAt_pos hFd hpos
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hFd x).continuousAt
  have hF0 : F 0 = 0 := by simp [hF]
  have hFs : ∀ x, F (x + 2 * π) = F x + N := fun x => by
    have h1 : Function.Periodic ρ (2 * π) := hper
    have h2 := h1.intervalIntegral_add_eq x 0
    rw [zero_add, hmass] at h2
    simp only [hF]
    rw [← h2, integral_add_adjacent_intervals (hρ.intervalIntegrable _ _)
      (hρ.intervalIntegrable _ _)]
  -- a lower bound for `ρ`, hence `F` is onto
  have hsurj : Function.Surjective F := by
    have hper' : Function.Periodic ρ (2 * π) := hper
    obtain ⟨c, -, hc⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 two_pi_pos.le) hρ.continuousOn
    have hm : ∀ x, ρ c ≤ ρ x := fun x => by
      obtain ⟨y, hy, hxy⟩ := hper'.exists_mem_Ico₀ two_pi_pos x
      rw [hxy]
      exact hc (Ico_subset_Icc_self hy)
    have hge : ∀ {x y : ℝ}, x ≤ y → ρ c * (y - x) ≤ F y - F x := fun hxy =>
      mul_sub_le_image_sub_of_le_deriv (fun x => (hFd x).differentiableAt)
        (fun x => by rw [(hFd x).deriv]; exact hm x) hxy
    refine hFc.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (hpos c))
      filter_upwards [eventually_ge_atTop 0] with p hp
      have := hge hp
      simp only [id]
      linarith
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot (hpos c))
      filter_upwards [eventually_le_atBot 0] with p hp
      have := hge hp
      simp only [id]
      linarith
  set e : ℝ ≃o ℝ := hFm.orderIsoOfSurjective F hsurj with he
  have hFe : ∀ p, F (e.symm p) = p := fun p => e.apply_symm_apply p
  have heF : ∀ x, e.symm (F x) = x := fun x => e.symm_apply_apply x
  have hXd : ∀ p, HasDerivAt e.symm (1 / ρ (e.symm p)) p := fun p => by
    rw [one_div]
    exact (hFd _).of_local_left_inverse e.symm.continuous.continuousAt (hpos _).ne'
      (Eventually.of_forall hFe)
  have hX0 : e.symm 0 = 0 := by
    have := heF 0
    rwa [hF0] at this
  have hinv : IsInverseCDF N e.symm (fun p => 1 / ρ (e.symm p)) :=
    { hasDerivAt := hXd
      continuous_u := continuous_const.div (hρ.comp e.symm.continuous) fun p => (hpos _).ne'
      pos := fun p => one_div_pos.2 (hpos _)
      shift := fun p => by rw [← heF (e.symm p + 2 * π), hFs, hFe] }
  refine ⟨e.symm, hinv, hX0, ?_⟩
  ext s hs
  have hXm : Measurable e.symm := e.symm.continuous.measurable
  rw [Measure.map_apply hXm hs, Measure.restrict_apply (hXm hs), withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  have himg : e.symm ⁻¹' s ∩ Ioc (0 : ℝ) N = F '' (s ∩ Ioc 0 (2 * π)) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨e.symm p, ⟨h1, (hinv.mem_Ioc_iff hX0 p).2 h2⟩, hFe p⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      refine ⟨by rwa [Set.mem_preimage, heF], ?_⟩
      rw [← hinv.mem_Ioc_iff hX0, heF]
      exact h2
  have key := lintegral_image_eq_lintegral_abs_deriv_mul (s := s ∩ Ioc 0 (2 * π))
    (hs.inter measurableSet_Ioc)
    (fun x _ => (hFd x).hasDerivWithinAt) hFm.injective.injOn (fun _ => 1)
  rw [setLIntegral_one, ← himg] at key
  rw [key]
  refine lintegral_congr fun x => ?_
  rw [mul_one, abs_of_pos (hpos x)]

/-- Integrals against the density `ρ` in the variable `p = F(x)`. -/
theorem integral_comp_inverseCDF (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) {X : ℝ → ℝ}
    (hXc : Continuous X)
    (hX : (volume.restrict (Ioc (0 : ℝ) N)).map X =
      (volume.restrict (Ioc 0 (2 * π))).withDensity (fun x => ENNReal.ofReal (ρ x)))
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ p in (0 : ℝ)..N, g (X p) = ∫ x in (0 : ℝ)..2 * π, ρ x * g x := by
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N),
    intervalIntegral.integral_of_le two_pi_pos.le,
    ← integral_map hXc.measurable.aemeasurable hg.aestronglyMeasurable, hX,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul]

/-- **Theorem L on the circle, for continuous positive densities.**  Let `ρ` be continuous, positive
and `2π`-periodic with `∫_0^{2π} ρ = N ≥ 1`, and let `P` be any law of `N` points in `(0, 2π]` with
one-particle density `ρ` (the sum of the laws of the `N` points is `ρ dx`).  Assume that the points
are almost surely distinct and the energy is integrable; otherwise the energy is `+∞`.  Then, with
`w(x) = -log |2 sin (x / 2)| = -chordLog x`,
`E_P ∑_{i ≠ j} w(x i - x j) - ∬ ρ(x) ρ(y) w(x - y) ≥ -∫ ρ log ρ - N log (2 π)`. -/
theorem theoremL_circle_of_continuous (hN : 0 < N) (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (hper : ∀ x, ρ (x + 2 * π) = ρ x) (hmass : ∫ x in (0 : ℝ)..2 * π, ρ x = N)
    (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P]
    (hP : ∑ i, P.map (fun x => x i) =
      (volume.restrict (Ioc 0 (2 * π))).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j)
    (hint : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      -log |2 * sin ((x i - x j) / 2)|) P) :
    -(∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x)) - N * log (2 * π) ≤
      ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -log |2 * sin ((x i - x j) / 2)| ∂P -
      ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        ρ x * ρ y * -log |2 * sin ((x - y) / 2)| := by
  obtain ⟨X, h, h0, hX⟩ := exists_inverseCDF hN hρ hpos hper hmass
  have hlog : ∀ t, log |2 * sin (t / 2)| = chordLog t := fun t => log_abs _
  simp only [hlog, Finset.sum_neg_distrib] at hint ⊢
  have key := h.law_inequality hN h0 (hP.trans hX.symm) hne (by simpa using hint.neg)
  have e1 : ∫ p in (0 : ℝ)..N, log (1 / ρ (X p)) = -∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x) := by
    rw [integral_comp_inverseCDF hρ hpos h.continuous hX (g := fun x => log (1 / ρ x))
      (by fun_prop), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [one_div, log_inv]
    ring
  have hm : Measurable fun x : ℝ × ℝ => chordLog (x.2 - x.1) :=
    measurable_chordLog.comp (by fun_prop)
  have e2 : ∫ p in (0 : ℝ)..N, ∫ q in (0 : ℝ)..N, chordLog (X q - X p) =
      ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, ρ x * ρ y * chordLog (x - y) := by
    have e3 : ∀ x, ∫ q in (0 : ℝ)..N, chordLog (X q - x) =
        ∫ y in (0 : ℝ)..2 * π, ρ y * chordLog (y - x) := fun x =>
      integral_comp_inverseCDF hρ hpos h.continuous hX (g := fun y => chordLog (y - x))
        (measurable_chordLog.comp (by fun_prop))
    simp only [e3]
    rw [integral_comp_inverseCDF hρ hpos h.continuous hX
      (g := fun x => ∫ y in (0 : ℝ)..2 * π, ρ y * chordLog (y - x)) ?_]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [chordLog_sub_comm x y]
      ring
    · simp only [intervalIntegral.integral_of_le two_pi_pos.le]
      refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
        (f := fun x y => ρ y * chordLog (y - x)) (Measurable.stronglyMeasurable ?_))
      exact (hρ.measurable.comp measurable_snd).mul hm
  have e4 : ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, ρ x * ρ y * -chordLog (x - y) =
      -∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, ρ x * ρ y * chordLog (x - y) := by
    simp only [mul_neg, intervalIntegral.integral_neg]
  rw [e1, e2] at key
  rw [e4, MeasureTheory.integral_neg]
  linarith

end LogGas

#print axioms LogGas.theoremL_circle_of_continuous
