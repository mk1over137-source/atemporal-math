/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import LogGas.PhaseShift

@[expose] public section

/-!
# The average over the phase: the sharp inequality for the comonotone law on the circle
-/

open Set Filter Topology Real MeasureTheory intervalIntegral

namespace LogGas

theorem measurable_chordLog : Measurable chordLog := by
  have h : Continuous fun t : ℝ => 2 * sin (t / 2) := by fun_prop
  exact measurable_log.comp h.measurable

theorem integral_log_sin_pi_div_pi : ∫ a in (0 : ℝ)..1, log (sin (π * a) / π) = -log (2 * π) := by
  have h1 : ∫ a in (0 : ℝ)..1, log (sin (π * a)) = -log 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => log (sin x)) pi_ne_zero, mul_zero, mul_one,
      integral_log_sin_zero_pi, smul_eq_mul]
    field_simp
  have h2 : IntervalIntegrable (fun a => log (sin (π * a))) volume 0 1 := by
    have := (intervalIntegrable_log_sin (a := 0) (b := π)).comp_mul_left (c := π)
    simpa [pi_ne_zero, Function.comp_def] using this
  calc ∫ a in (0 : ℝ)..1, log (sin (π * a) / π) = ∫ a in (0 : ℝ)..1, (log (sin (π * a)) - log π) := by
        refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun a ha => ?_
        exact log_div (sin_pi_mul_pos ha).ne' pi_ne_zero
    _ = -log (2 * π) := by
        rw [intervalIntegral.integral_sub h2 intervalIntegrable_const, h1,
          intervalIntegral.integral_const, log_mul two_ne_zero pi_ne_zero]
        simp
        ring

theorem intervalIntegrable_log_sin_pi_div_pi :
    IntervalIntegrable (fun a => log (sin (π * a) / π)) volume 0 1 := by
  by_contra h
  have := intervalIntegral.integral_undef h
  rw [integral_log_sin_pi_div_pi, neg_eq_zero] at this
  exact (log_pos (by linarith [pi_gt_three])).ne' this

/-- `∑ i < N, ∫_0^1 g (i + t) dt = ∫_0^N g` for integrable `g`. -/
theorem sum_integral_shift {g : ℝ → ℝ} {N : ℕ} (hg : IntervalIntegrable g volume 0 N) :
    (∀ j ∈ Finset.range N, IntervalIntegrable (fun a => g (j + a)) volume 0 1) ∧
    ∑ j ∈ Finset.range N, ∫ a in (0 : ℝ)..1, g (j + a) = ∫ p in (0 : ℝ)..N, g p := by
  have hsub : ∀ k < N, IntervalIntegrable g volume (k : ℕ) ((k + 1 : ℕ) : ℝ) := fun k hk => by
    refine hg.mono_set (uIcc_subset_uIcc ?_ ?_) <;> rw [uIcc_of_le (Nat.cast_nonneg N)]
    · exact ⟨Nat.cast_nonneg k, by exact_mod_cast hk.le⟩
    · exact ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩
  refine ⟨fun j hj => ?_, ?_⟩
  · have := (hsub j (Finset.mem_range.1 hj)).comp_add_left (j : ℝ)
    simpa using this
  · have h := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := fun k : ℕ => (k : ℝ)) (n := N) hsub
    simp only [Nat.cast_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_comp_add_left]
    simp

namespace IsInverseCDF

variable {N : ℕ} {X u : ℝ → ℝ}

/-- A bound for the logarithm of the chord that depends on the shift only. -/
theorem exists_abs_chordLog_le (h : IsInverseCDF N X u) (hN : 0 < N) :
    ∃ C : ℝ, ∀ a ∈ Ioc (0 : ℝ) N, ∀ p,
      |chordLog (X (p + a) - X p)| ≤ C + (|log a| + |log (N - a)|) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨m, M, hm, hmM, hb⟩ := h.exists_bounds hN
  refine ⟨log 2 + |log (2 / π * m / N)|, fun a ha p => ?_⟩
  have hl2 : 0 < log 2 := log_pos one_lt_two
  rcases ha.2.eq_or_lt with rfl | haN
  · have h0 : chordLog (X (p + N) - X p) = 0 := by
      rw [h.shift, add_sub_cancel_left, ← zero_add (2 * π), chordLog_add_two_pi, chordLog_zero]
    rw [h0, abs_zero]
    positivity
  have h1 := h.mul_le_sub (fun p => (hb p).1) (show p ≤ p + a by linarith [ha.1])
  have h2 := h.mul_le_sub (fun p => (hb p).1) (show p + a ≤ p + N by linarith)
  rw [add_sub_cancel_left] at h1
  rw [h.shift, add_sub_add_left_eq_sub] at h2
  set D := X (p + a) - X p with hD
  have hD0 : 0 < D := h.sub_pos ha.1 p
  have hD1 : D < 2 * π := h.sub_lt haN p
  have hNa : 0 < N - a := by linarith
  have key : 2 / π * m / N * (a * (N - a)) ≤ 2 * sin (D / 2) := by
    rcases le_total D π with hle | hle
    · have h4 := mul_le_sin (x := D / 2) (by linarith) (by linarith)
      calc 2 / π * m / N * (a * (N - a)) = 2 / π * (m * a) * ((N - a) / N) := by ring
        _ ≤ 2 / π * (m * a) * 1 := by
            refine mul_le_mul_of_nonneg_left ((div_le_one hN').2 (by linarith [ha.1])) ?_
            have := ha.1
            positivity
        _ ≤ 2 / π * D := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * (2 / π * (D / 2)) := by ring
        _ ≤ _ := by linarith
    · have h4 := mul_le_sin (x := π - D / 2) (by linarith) (by linarith)
      rw [sin_pi_sub] at h4
      calc 2 / π * m / N * (a * (N - a)) = 2 / π * (m * (N - a)) * (a / N) := by ring
        _ ≤ 2 / π * (m * (N - a)) * 1 := by
            refine mul_le_mul_of_nonneg_left ((div_le_one hN').2 haN.le) ?_
            positivity
        _ ≤ 2 / π * (2 * π - D) := by
            rw [mul_one]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
        _ = 2 * (2 / π * (π - D / 2)) := by ring
        _ ≤ _ := by linarith
  have hpos : 0 < 2 / π * m / N * (a * (N - a)) := by
    have := ha.1
    positivity
  have e1 : log (2 / π * m / N) + (log a + log (N - a)) ≤ chordLog D := by
    rw [← log_mul ha.1.ne' hNa.ne', ← log_mul (by positivity) (mul_pos ha.1 hNa).ne']
    exact log_le_log hpos key
  have e2 := chordLog_le D
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (log (2 / π * m / N)), neg_abs_le (log a), neg_abs_le (log (N - a))],
    by linarith [abs_nonneg (log (2 / π * m / N)), abs_nonneg (log a), abs_nonneg (log (N - a))]⟩

/-- The kernel is integrable on the square. -/
theorem integrable_chordLog (h : IsInverseCDF N X u) (hN : 0 < N) :
    Integrable (fun z : ℝ × ℝ => chordLog (X (z.1 + z.2) - X z.1))
      ((volume.restrict (Ioc (0 : ℝ) N)).prod (volume.restrict (Ioc (0 : ℝ) N))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨C, hC⟩ := h.exists_abs_chordLog_le hN
  have hi : IntervalIntegrable (fun a => C + (|log a| + |log (N - a)|)) volume 0 N := by
    have h1 : IntervalIntegrable (fun a => |log a|) volume 0 N := intervalIntegrable_log'.abs
    have h2 : IntervalIntegrable (fun a => |log (N - a)|) volume 0 N := by
      have := (intervalIntegrable_log' (a := N) (b := 0)).comp_sub_left (N : ℝ)
      simpa using this.abs
    exact intervalIntegrable_const.add (h1.add h2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hN'.le] at hi
  have hXm : Measurable X := h.continuous.measurable
  refine Integrable.mono' (hi.comp_snd (volume.restrict (Ioc (0 : ℝ) N))) ?_ ?_
  · refine (measurable_chordLog.comp ?_).aestronglyMeasurable
    exact (hXm.comp (measurable_fst.add measurable_snd)).sub (hXm.comp measurable_fst)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    exact hC z.2 hz.2 z.1

theorem intervalIntegrable_shiftEnergy (h : IsInverseCDF N X u) (hN : 0 < N) :
    IntervalIntegrable (shiftEnergy N X) volume 0 N := by
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hN']
  have := (h.integrable_chordLog hN).integral_prod_right
  refine this.congr (Eventually.of_forall fun a => ?_)
  simp only [shiftEnergy]
  rw [intervalIntegral.integral_of_le hN']

/-- `∫_0^N Φ` is the double integral of the kernel. -/
theorem integral_shiftEnergy (h : IsInverseCDF N X u) (hN : 0 < N) :
    ∫ a in (0 : ℝ)..N, shiftEnergy N X a =
      ∫ p in (0 : ℝ)..N, ∫ q in (0 : ℝ)..N, chordLog (X q - X p) := by
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : ∫ a in (0 : ℝ)..N, shiftEnergy N X a =
      ∫ p in (0 : ℝ)..N, ∫ a in (0 : ℝ)..N, chordLog (X (p + a) - X p) := by
    simp only [shiftEnergy, intervalIntegral.integral_of_le hN']
    exact (integral_integral_swap (h.integrable_chordLog hN)).symm
  rw [h1]
  refine intervalIntegral.integral_congr fun p _ => ?_
  have h2 := integral_shift N (g := fun q => chordLog (X q - X p)) (fun q => by
    rw [h.shift, add_sub_right_comm, chordLog_add_two_pi]) p
  simp only [add_comm p]
  exact h2

/-- **The sharp inequality for the comonotone law on the circle** (average of `P_a` over the phase):
`∑_{0<j<N} ∫_0^N -log |2 sin ((X(p+j) - X(p))/2)| dp - ∬ -log |2 sin ((X(q) - X(p))/2)| dq dp`
is at least `∫_0^N log X' dp - N log (2 π)`.  (The term `j = 0` of the sum below is `0`.) -/
theorem comonotone_inequality (h : IsInverseCDF N X u) (hN : 0 < N) :
    (∫ p in (0 : ℝ)..N, log (u p)) - N * log (2 * π) ≤
      (∫ p in (0 : ℝ)..N, ∫ q in (0 : ℝ)..N, chordLog (X q - X p)) -
      ∑ j ∈ Finset.range N, ∫ p in (0 : ℝ)..N, chordLog (X (p + j) - X p) := by
  have hi := h.intervalIntegrable_shiftEnergy hN
  obtain ⟨s1, s2⟩ := sum_integral_shift hi
  rw [← h.integral_shiftEnergy hN, ← s2, ← intervalIntegral.integral_finsetSum s1]
  set S := ∑ j ∈ Finset.range N, ∫ p in (0 : ℝ)..N, chordLog (X (p + j) - X p) with hS
  set I := ∫ p in (0 : ℝ)..N, log (u p) with hI
  have hF : IntervalIntegrable (fun a => ∑ j ∈ Finset.range N, shiftEnergy N X (j + a)) volume 0 1 := by
    have := IntervalIntegrable.sum _ s1
    simpa only [Finset.sum_fn] using this
  have key : ∫ a in (0 : ℝ)..1, (I + N * log (sin (π * a) / π)) ≤
      ∫ a in (0 : ℝ)..1, (∑ j ∈ Finset.range N, shiftEnergy N X (j + a) - S) :=
    integral_mono_on_of_le_Ioo zero_le_one
      (intervalIntegrable_const.add (intervalIntegrable_log_sin_pi_div_pi.const_mul _))
      (hF.sub intervalIntegrable_const) fun a ha => h.phase_shift_inequality hN ha
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_log_sin_pi_div_pi.const_mul _), intervalIntegral.integral_const_mul,
    integral_log_sin_pi_div_pi, intervalIntegral.integral_sub hF intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const] at key
  simp only [sub_zero, one_smul] at key
  linarith

end IsInverseCDF

end LogGas

#print axioms LogGas.IsInverseCDF.comonotone_inequality
