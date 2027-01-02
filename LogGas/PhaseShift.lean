/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import LogGas.Comonotone

@[expose] public section

/-!
# The phase-shifted inequality and its average

`phase_shift_inequality` is the inequality `P_a` for the kernel `-log |2 sin (x / 2)|`, and
`comonotone_inequality` is its average over `a`: the sharp lower bound for the comonotone law.
-/

open Set Filter Topology Real MeasureTheory intervalIntegral

namespace LogGas

namespace IsInverseCDF

variable {N : ℕ} {X u : ℝ → ℝ}

/-- `u` is bounded from above and away from `0`. -/
theorem exists_bounds (h : IsInverseCDF N X u) (hN : 0 < N) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ p, m ≤ u p ∧ u p ≤ M := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hper : Function.Periodic u N := h.u_shift
  obtain ⟨c, -, hc⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hN'.le)
    h.continuous_u.continuousOn
  obtain ⟨d, -, hd⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hN'.le)
    h.continuous_u.continuousOn
  have key : ∀ p, u c ≤ u p ∧ u p ≤ u d := fun p => by
    obtain ⟨y, hy, hpy⟩ := hper.exists_mem_Ico₀ hN' p
    rw [hpy]
    exact ⟨hc (Ico_subset_Icc_self hy), hd (Ico_subset_Icc_self hy)⟩
  exact ⟨u c, u d, h.pos c, (key c).2, key⟩

theorem mul_le_sub (h : IsInverseCDF N X u) {m : ℝ} (hm : ∀ p, m ≤ u p) {p q : ℝ} (hpq : p ≤ q) :
    m * (q - p) ≤ X q - X p :=
  mul_sub_le_image_sub_of_le_deriv (fun p => (h.hasDerivAt p).differentiableAt)
    (fun p => by rw [(h.hasDerivAt p).deriv]; exact hm p) hpq

theorem sub_le_mul (h : IsInverseCDF N X u) {M : ℝ} (hM : ∀ p, u p ≤ M) {p q : ℝ} (hpq : p ≤ q) :
    X q - X p ≤ M * (q - p) :=
  image_sub_le_mul_sub_of_deriv_le (fun p => (h.hasDerivAt p).differentiableAt)
    (fun p => by rw [(h.hasDerivAt p).deriv]; exact hM p) hpq

/-- The singular part: `Φ(a) - N log (sin (π a) / π) → ∫ log u` as `a → 0+`. -/
theorem tendsto_shiftEnergy_zero (h : IsInverseCDF N X u) (hN : 0 < N) :
    Tendsto (fun a => shiftEnergy N X a - N * log (sin (π * a) / π)) (𝓝[>] 0)
      (𝓝 (∫ p in (0 : ℝ)..N, log (u p))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨m, M, hm, hmM, hb⟩ := h.exists_bounds hN
  have hM : 0 < M := hm.trans_le hmM
  set δ : ℝ := min (1 / 2) (π / M) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ0
  have hmem : ∀ a ∈ Ioo 0 δ, a < N := fun a ha => by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := ha.2.trans_le (min_le_left _ _)
    linarith
  have hsin : ∀ a ∈ Ioo 0 δ, 0 < sin (π * a) / π ∧ 2 / π * a ≤ sin (π * a) / π ∧
      sin (π * a) / π ≤ a := fun a ha => by
    have ha2 := ha.2.trans_le (min_le_left _ _)
    have h1 : 0 < π * a := mul_pos pi_pos ha.1
    have h2 := mul_le_sin h1.le (by nlinarith [pi_pos])
    have h3 : 2 / π * a ≤ sin (π * a) / π := by
      rw [le_div_iff₀ pi_pos]
      calc _ = 2 / π * (π * a) := by ring
        _ ≤ _ := h2
    refine ⟨lt_of_lt_of_le (mul_pos (by positivity) ha.1) h3, h3, ?_⟩
    rw [div_le_iff₀ pi_pos, mul_comm a]
    exact (sin_lt h1).le
  have hD : ∀ a ∈ Ioo 0 δ, ∀ p, 2 / π * m * a ≤ 2 * sin ((X (p + a) - X p) / 2) ∧
      2 * sin ((X (p + a) - X p) / 2) ≤ M * a := fun a ha p => by
    have h1 := h.mul_le_sub (fun p => (hb p).1) (show p ≤ p + a by linarith [ha.1])
    have h2 := h.sub_le_mul (fun p => (hb p).2) (show p ≤ p + a by linarith [ha.1])
    rw [add_sub_cancel_left] at h1 h2
    have h3 : M * a < π := by
      have := ha.2.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hM, mul_comm] at this
    have h0 := h.sub_pos ha.1 p
    have h4 := mul_le_sin (x := (X (p + a) - X p) / 2) (by linarith) (by linarith)
    have h5 := sin_lt (x := (X (p + a) - X p) / 2) (by linarith)
    refine ⟨?_, by linarith⟩
    calc 2 / π * m * a = 2 / π * (m * a) := by ring
      _ ≤ 2 / π * (X (p + a) - X p) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (2 / π * ((X (p + a) - X p) / 2)) := by ring
      _ ≤ _ := by linarith
  have hDpos : ∀ a ∈ Ioo 0 δ, ∀ p, 0 < 2 * sin ((X (p + a) - X p) / 2) := fun a ha p =>
    lt_of_lt_of_le (mul_pos (by positivity) ha.1) (hD a ha p).1
  have heq : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∫ p in (0 : ℝ)..N, (chordLog (X (p + a) - X p) -
      log (sin (π * a) / π)) = shiftEnergy N X a - N * log (sin (π * a) / π) := by
    filter_upwards [hsmall] with a ha
    rw [intervalIntegral.integral_sub
      ((h.continuous_chordLog ha.1 (hmem a ha)).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, shiftEnergy]
  refine Tendsto.congr' heq ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => |log (2 / π * m)| + |log (M * (π / 2))|) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hsmall] with a ha
    exact ((h.continuous_chordLog ha.1 (hmem a ha)).sub continuous_const).aestronglyMeasurable
  · filter_upwards [hsmall] with a ha
    refine Eventually.of_forall fun p _ => ?_
    obtain ⟨s0, s1, s2⟩ := hsin a ha
    obtain ⟨d1, d2⟩ := hD a ha p
    have ha0 := ha.1
    have e1 : log (2 / π * m) ≤ chordLog (X (p + a) - X p) - log (sin (π * a) / π) := by
      rw [chordLog, ← log_div (hDpos a ha p).ne' s0.ne']
      refine log_le_log (by positivity) ?_
      rw [le_div_iff₀ s0]
      exact (mul_le_mul_of_nonneg_left s2 (by positivity)).trans d1
    have e2 : chordLog (X (p + a) - X p) - log (sin (π * a) / π) ≤ log (M * (π / 2)) := by
      rw [chordLog, ← log_div (hDpos a ha p).ne' s0.ne']
      refine log_le_log (div_pos (hDpos a ha p) s0) ?_
      rw [div_le_iff₀ s0]
      refine d2.trans ?_
      calc M * a = M * (π / 2) * (2 / π * a) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left s1 (by positivity)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (log (2 / π * m)), abs_nonneg (log (M * (π / 2)))],
      by linarith [le_abs_self (log (M * (π / 2))), abs_nonneg (log (2 / π * m))]⟩
  · refine Eventually.of_forall fun p _ => ?_
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun a ha => (mem_Ioi.1 ha).ne'
    have t1 : Tendsto (fun a => a⁻¹ * (2 * sin ((X (p + a) - X p) / 2))) (𝓝[>] 0) (𝓝 (u p)) := by
      have h1 : HasDerivAt (fun a => X (p + a)) (u p) 0 := by
        have := HasDerivAt.comp_const_add p 0 (f := X) (f' := u p) (by simpa using h.hasDerivAt p)
        exact this
      have h2 := (((h1.sub_const (X p)).div_const 2).sin).const_mul 2
      have h3 := (hasDerivAt_iff_tendsto_slope_zero.1 h2).mono_left hle
      simp only [zero_add, add_zero, sub_self, zero_div, sin_zero, mul_zero, sub_zero, cos_zero,
        one_mul, smul_eq_mul, mul_div_cancel₀ (u p) (two_ne_zero' ℝ)] at h3
      exact h3
    have t2 : Tendsto (fun a => a⁻¹ * (sin (π * a) / π)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : HasDerivAt (fun a => π * a) (π * 1) 0 := (hasDerivAt_id 0).const_mul π
      have h2 := h1.sin.div_const π
      have h3 := (hasDerivAt_iff_tendsto_slope_zero.1 h2).mono_left hle
      simpa [pi_ne_zero] using h3
    have t3 := (t1.div t2 one_ne_zero).log (by rw [div_one]; exact (h.pos p).ne')
    rw [div_one] at t3
    refine t3.congr' ?_
    filter_upwards [hsmall] with a ha
    rw [chordLog, ← log_div (hDpos a ha p).ne' (hsin a ha).1.ne']
    congr 1
    simp only [Pi.div_apply]
    have := ha.1.ne'
    field_simp

theorem phaseEnergy_one_sub (h : IsInverseCDF N X u) (a : ℝ) :
    phaseEnergy N X u (1 - a) = phaseEnergy N X u a := by
  have key : ∑ j ∈ Finset.range N, shiftEnergy N X (j + (1 - a)) =
      ∑ j ∈ Finset.range N, shiftEnergy N X (j + a) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← h.shiftEnergy_sub]
    congr 1
    have h1 : j + 1 ≤ N := Finset.mem_range.1 hj
    rw [Nat.sub_sub, add_comm 1 j, Nat.cast_sub h1]
    push_cast
    ring
  rw [phaseEnergy, key, phaseEnergy]

theorem _root_.LogGas.liouville_one_sub (a : ℝ) : liouville (1 - a) = liouville a := by
  rw [liouville, mul_sub, mul_one, sin_pi_sub, liouville]

theorem tendsto_phaseEnergy_zero (h : IsInverseCDF N X u) (hN : 0 < N) :
    Tendsto (fun a => phaseEnergy N X u a - liouville a) (𝓝[>] 0) (𝓝 0) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h0 := h.tendsto_shiftEnergy_zero hN
  have hj : Tendsto (fun a => ∑ j ∈ Finset.range n, shiftEnergy (n + 1) X ((j + 1 : ℕ) + a))
      (𝓝[>] 0) (𝓝 (∑ j ∈ Finset.range n, shiftEnergy (n + 1) X (j + 1 : ℕ))) := by
    refine tendsto_finsetSum _ fun j hj => ?_
    have hmem : ((j + 1 : ℕ) : ℝ) ∈ Ioo (0 : ℝ) (n + 1 : ℕ) :=
      ⟨by positivity, by exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.1 hj)⟩
    have hc := (h.hasDerivAt_shiftEnergy hmem).continuousAt
    have h2 : Tendsto (fun a : ℝ => ((j + 1 : ℕ) : ℝ) + a) (𝓝[>] 0) (𝓝 ((j + 1 : ℕ) : ℝ)) := by
      have : Tendsto (fun a : ℝ => ((j + 1 : ℕ) : ℝ) + a) (𝓝 0) (𝓝 (((j + 1 : ℕ) : ℝ) + 0)) :=
        (continuous_const.add continuous_id).tendsto _
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp h2
  have h3 := ((h0.neg.sub hj).add_const ((∫ p in (0 : ℝ)..(n + 1 : ℕ), log (u p)) +
    ∑ j ∈ Finset.range n, shiftEnergy (n + 1) X (j + 1 : ℕ))).const_mul (2 / ((n + 1 : ℕ) : ℝ))
  have e0 : 2 / ((n + 1 : ℕ) : ℝ) * (-(∫ p in (0 : ℝ)..(n + 1 : ℕ), log (u p)) -
      ∑ j ∈ Finset.range n, shiftEnergy (n + 1) X (j + 1 : ℕ) +
      ((∫ p in (0 : ℝ)..(n + 1 : ℕ), log (u p)) +
        ∑ j ∈ Finset.range n, shiftEnergy (n + 1) X (j + 1 : ℕ))) = 0 := by ring
  rw [e0] at h3
  refine h3.congr fun a => ?_
  rw [phaseEnergy, Finset.sum_range_succ', Finset.sum_range_succ' (fun j => shiftEnergy _ X j),
    Nat.cast_zero, zero_add, shiftEnergy_zero, liouville]
  field_simp
  ring

/-- **The phase-shifted inequality `P_a`, first form.** -/
theorem phaseEnergy_le (h : IsInverseCDF N X u) (hN : 0 < N) :
    ∀ a ∈ Ioo (0 : ℝ) 1, phaseEnergy N X u a ≤ liouville a := by
  have d1 : ∀ a ∈ Ioo (0 : ℝ) 1, HasDerivAt (phaseEnergy N X u) (2 / N *
      -∑ j ∈ Finset.range N, ∫ p in (0 : ℝ)..N, chordCot (X p - X (p - (j + a))) * u p) a := by
    intro a ha
    refine HasDerivAt.const_mul _ (((HasDerivAt.fun_sum fun j hj => ?_).const_sub _).add_const _)
    exact (h.hasDerivAt_shiftEnergy (add_mem_Ioo ha hj)).comp_const_add (j : ℝ) a
  have d2 : ∀ a ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun a => 2 / N *
      -∑ j ∈ Finset.range N, ∫ p in (0 : ℝ)..N, chordCot (X p - X (p - (j + a))) * u p)
      (2 / N * -∑ j ∈ Finset.range N, -∫ p in (0 : ℝ)..N, u p * u (p + (j + a)) *
        chordInvSq (X p - X (p + (j + a)))) a := by
    intro a ha
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j hj => ?_).fun_neg
    exact (h.hasDerivAt_shiftEnergy' (add_mem_Ioo ha hj)).comp_const_add (j : ℝ) a
  refine le_liouville d1 d2 (fun a ha => ?_) (h.tendsto_phaseEnergy_zero hN) ?_
  · refine (h.two_mul_exp_le hN ha).trans_eq ?_
    rw [Finset.sum_neg_distrib, neg_neg]
  · have h1 : Tendsto (fun a : ℝ => 1 - a) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun a : ℝ => 1 - a) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto _
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact mem_Ioi.2 (_root_.sub_pos.2 ha)
    refine ((h.tendsto_phaseEnergy_zero hN).comp h1).congr fun a => ?_
    simp only [Function.comp, h.phaseEnergy_one_sub, liouville_one_sub]

/-- **The phase-shifted inequality `P_a`** for the kernel `log |2 sin (x / 2)|`, for every `N ≥ 1` and
every continuous positive density on the circle.  Here `X` is the inverse distribution function and
`u = X'`; `chordLog t = log |2 sin (t / 2)|`. -/
theorem phase_shift_inequality (h : IsInverseCDF N X u) (hN : 0 < N) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    (∫ p in (0 : ℝ)..N, log (u p)) + N * log (sin (π * a) / π) ≤
      ∑ j ∈ Finset.range N, (∫ p in (0 : ℝ)..N, chordLog (X (p + (j + a)) - X p)) -
      ∑ j ∈ Finset.range N, ∫ p in (0 : ℝ)..N, chordLog (X (p + j) - X p) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key := h.phaseEnergy_le hN a ha
  rw [phaseEnergy, liouville, div_mul_eq_mul_div, div_le_iff₀ hN'] at key
  simp only [shiftEnergy] at key
  linarith

end IsInverseCDF

end LogGas

#print axioms LogGas.IsInverseCDF.phase_shift_inequality
