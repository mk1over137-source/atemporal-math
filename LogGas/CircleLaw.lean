/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import LogGas.Reduction

@[expose] public section

/-!
# The logarithmic kernel: any law against the comonotone law, and the sharp inequality for
# continuous positive densities on the circle
-/

open Set Filter Topology Real MeasureTheory intervalIntegral

namespace LogGas

theorem chordLog_abs (t : ℝ) : chordLog |t| = chordLog t := by
  rcases abs_choice t with h | h
  · rw [h]
  · rw [h, chordLog_neg]

/-! ### Smooth convex kernels below `-log |2 sin (t / 2)|` -/

/-- The affine map of `[0, 2π]` onto `[d, 2π - d]`. -/
noncomputable def squeeze (d t : ℝ) : ℝ := d + (1 - d / π) * t

theorem squeeze_mem {d : ℝ} (hd : d ∈ Ioo 0 π) {t : ℝ} (ht : t ∈ Icc 0 (2 * π)) :
    squeeze d t ∈ Ioo 0 (2 * π) := by
  have h1 : 0 < 1 - d / π := by rw [sub_pos, div_lt_one pi_pos]; exact hd.2
  have h2 : (1 - d / π) * (2 * π) = 2 * π - 2 * d := by field_simp
  have h3 := mul_nonneg h1.le ht.1
  have h4 := mul_le_mul_of_nonneg_left ht.2 h1.le
  exact ⟨by unfold squeeze; linarith [hd.1], by unfold squeeze; linarith [hd.1]⟩

theorem squeeze_symm (d t : ℝ) : squeeze d (2 * π - t) = 2 * π - squeeze d t := by
  unfold squeeze
  field_simp
  ring

theorem chordLog_two_pi_sub (t : ℝ) : chordLog (2 * π - t) = chordLog t := by
  rw [chordLog_sub_comm, chordLog_sub_two_pi]

theorem chordLog_le_squeeze {d : ℝ} (hd : d ∈ Ioo 0 π) {t : ℝ} (ht : t ∈ Ioo 0 (2 * π)) :
    chordLog t ≤ chordLog (squeeze d t) := by
  wlog hle : t ≤ π generalizing t
  · have := this (t := 2 * π - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith)
    rwa [squeeze_symm, chordLog_two_pi_sub, chordLog_two_pi_sub] at this
  have h1 : squeeze d t - t = d * (1 - t / π) := by
    unfold squeeze
    ring
  have h2 : t / π ≤ 1 := (div_le_one pi_pos).2 hle
  have h3 : t ≤ squeeze d t := by
    rw [← sub_nonneg, h1]
    exact mul_nonneg hd.1.le (by linarith)
  have h4 : squeeze d t ≤ π := by
    have h5 : π - squeeze d t = (1 - d / π) * (π - t) := by
      unfold squeeze
      field_simp
      ring
    rw [← sub_nonneg, h5]
    refine mul_nonneg ?_ (by linarith)
    rw [sub_nonneg, div_le_one pi_pos]
    exact hd.2.le
  refine log_le_log (two_sin_half_pos ht.1 ht.2) ?_
  have := sin_le_sin_of_le_of_le_pi_div_two (x := t / 2) (y := squeeze d t / 2)
    (by linarith [ht.1, pi_pos]) (by linarith) (by linarith)
  linarith

theorem tendsto_squeeze (t : ℝ) : Tendsto (fun d => squeeze d t) (𝓝[>] 0) (𝓝 t) := by
  have h : Continuous fun d => squeeze d t := by unfold squeeze; fun_prop
  have h2 := h.tendsto 0
  simp only [squeeze, zero_div, sub_zero, one_mul, zero_add] at h2
  exact h2.mono_left nhdsWithin_le_nhds

namespace IsInverseCDF

variable {N : ℕ} {X u : ℝ → ℝ}

theorem abs_sub_mem (h : IsInverseCDF N X u) {i j : Fin N} (hij : i ≠ j) (τ : ℝ) :
    |X (τ + i) - X (τ + j)| ∈ Ioo 0 (2 * π) := by
  wlog hlt : i < j generalizing i j
  · rw [abs_sub_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have h1 : (0 : ℝ) < (j : ℕ) - (i : ℕ) := _root_.sub_pos.2 (by exact_mod_cast hlt)
  have h2 : ((j : ℕ) : ℝ) - (i : ℕ) < N := by
    have h3 : ((j : ℕ) : ℝ) < N := by exact_mod_cast j.2
    have h4 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    linarith
  have e : τ + j = τ + i + ((j : ℕ) - (i : ℕ) : ℝ) := by ring
  rw [abs_sub_comm, e, abs_of_pos (h.sub_pos h1 _)]
  exact ⟨h.sub_pos h1 _, h.sub_lt h2 _⟩

theorem continuous_chordLog_abs (h : IsInverseCDF N X u) {i j : Fin N} (hij : i ≠ j) :
    Continuous fun τ => chordLog |X (τ + i) - X (τ + j)| := by
  have hc := h.continuous
  exact continuousOn_chordLog.comp_continuous (by fun_prop) fun τ => h.abs_sub_mem hij τ

/-- The energy of the comonotone law, with the points labelled `τ, τ + 1, ..., τ + N - 1`. -/
theorem integral_comonotone_energy (h : IsInverseCDF N X u) :
    ∫ τ in (0 : ℝ)..1, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      chordLog |X (τ + i) - X (τ + j)| =
    ∑ j ∈ Finset.range N, ∫ p in (0 : ℝ)..N, chordLog (X (p + j) - X p) := by
  set L : ℝ → ℝ → ℝ := fun p q => chordLog (X p - X q) with hL
  have hLper : ∀ p q, L p (q + N) = L p q := fun p q => by
    simp only [hL, h.shift]
    rw [← sub_sub, chordLog_sub_two_pi]
  have hLs : ∀ p b, L p (p + b) = chordLog (X (p + b) - X p) := fun p b => chordLog_sub_comm _ _
  have hLc : ∀ j ∈ Finset.range N, Continuous fun p => L p (p + (j + 0 : ℝ)) := fun j hj => by
    simp only [hLs, add_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using continuous_const
    · exact h.continuous_chordLog (by exact_mod_cast hj0) (by exact_mod_cast Finset.mem_range.1 hj)
  have e1 : ∀ τ : ℝ, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, chordLog |X (τ + i) - X (τ + j)| =
      ∑ i : Fin N, ∑ j ∈ Finset.range N, L (τ + i) (τ + i + (j + 0)) := fun τ => by
    rw [← sum_sum_eq hLper 0 τ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp [hL, chordLog_abs]
  simp only [e1]
  rw [integral_sum_shift (g := fun p => ∑ j ∈ Finset.range N, L p (p + (j + 0)))
    (continuous_finsetSum _ hLc),
    intervalIntegral.integral_finsetSum fun j hj => (hLc j hj).intervalIntegrable _ _]
  simp only [hLs, add_zero]

/-- **Any law costs at least as much as the comonotone law**, for the kernel
`-log |2 sin (x / 2)|` on the circle.  `P` is a law of `N` points in `(0, 2π]` with the one-particle
density of the comonotone law, `x i ≠ x j` almost surely, and the energy is integrable.  (Otherwise
the energy of `P` is `+∞`.) -/
theorem comonotone_le_energy (h : IsInverseCDF N X u) (hN : 0 < N) (h0 : X 0 = 0)
    {P : Measure (Fin N → ℝ)} [IsProbabilityMeasure P]
    (hP : ∑ i, P.map (fun x => x i) = (volume.restrict (Ioc (0 : ℝ) N)).map X)
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j)
    (hint : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, chordLog (x i - x j)) P) :
    ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, chordLog (x i - x j) ∂P ≤
      ∑ j ∈ Finset.range N, ∫ p in (0 : ℝ)..N, chordLog (X (p + j) - X p) := by
  have hmem := h.ae_mem h0 hP
  -- the inequality for the squeezed kernels
  have key : ∀ d ∈ Ioo 0 π, ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, chordLog (x i - x j) ∂P ≤
      ∫ τ in (0 : ℝ)..1, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        chordLog (squeeze d |X (τ + i) - X (τ + j)|) := by
    intro d hd
    have hsq : ∀ t : ℝ, HasDerivAt (squeeze d) (1 - d / π) t := fun t => by
      have := ((hasDerivAt_id t).const_mul (1 - d / π)).const_add d
      rw [mul_one] at this
      exact this
    have hsqc : Continuous (squeeze d) := continuous_iff_continuousAt.2 fun t => (hsq t).continuousAt
    have hW := h.comonotone_le_of_smooth hN h0 (P := P) (f := fun t => -chordLog (squeeze d t))
      (f' := fun t => -(chordCot (squeeze d t) * (1 - d / π)))
      (k := fun t => chordInvSq (squeeze d (max 0 (min t (2 * π)))) * (1 - d / π) ^ 2)
      (measurable_chordLog.comp hsqc.measurable).neg
      (Continuous.mul (continuousOn_chordInvSq.comp_continuous (by fun_prop) fun t =>
        squeeze_mem hd ⟨le_max_left _ _, max_le two_pi_pos.le (min_le_right _ _)⟩) continuous_const)
      (fun t => mul_nonneg (by unfold chordInvSq; positivity) (sq_nonneg _))
      (fun t ht => ((hasDerivAt_chordLog (squeeze_mem hd ht).1 (squeeze_mem hd ht).2).comp
        (h₂ := chordLog) t (hsq t)).neg)
      (fun t ht => by
        rw [min_eq_left ht.2, max_eq_right ht.1]
        exact ((((hasDerivAt_chordCot (squeeze_mem hd ht).1 (squeeze_mem hd ht).2).comp
          (h₂ := chordCot) t (hsq t)).mul_const (1 - d / π)).neg).congr_deriv (by ring))
      (fun t _ => by simp only [squeeze_symm, chordLog_two_pi_sub]) hP hint.neg (by
        filter_upwards [hmem, hne] with x hx hx2
        simp only [Pi.neg_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        rw [neg_le_neg_iff, ← chordLog_abs (x i - x j)]
        refine chordLog_le_squeeze hd ⟨abs_pos.2 (sub_ne_zero.2 (hx2 i j
          (Finset.ne_of_mem_erase hj).symm)), abs_lt.2 ⟨?_, ?_⟩⟩
        · linarith [(hx i).1, (hx j).2]
        · linarith [(hx i).2, (hx j).1])
    simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hW
    rw [intervalIntegral.integral_neg, MeasureTheory.integral_neg, neg_le_neg_iff] at hW
    exact hW
  -- the limit `d → 0`
  rw [← h.integral_comonotone_energy]
  have hlim : Tendsto (fun d => ∫ τ in (0 : ℝ)..1, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      chordLog (squeeze d |X (τ + i) - X (τ + j)|)) (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..1,
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, chordLog |X (τ + i) - X (τ + j)|)) := by
    have hc := h.continuous
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun τ => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (|chordLog (|X (τ + i) - X (τ + j)|)| + log 2)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun d => Measurable.aestronglyMeasurable ?_
      refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        measurable_chordLog.comp ?_
      have : Continuous fun τ => squeeze d |X (τ + i) - X (τ + j)| := by
        unfold squeeze
        fun_prop
      exact this.measurable
    · filter_upwards [Ioo_mem_nhdsGT pi_pos] with d hd
      refine Eventually.of_forall fun τ _ => ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
      have h1 := h.abs_sub_mem (Finset.ne_of_mem_erase hj).symm τ
      have h2 := chordLog_le_squeeze hd h1
      have h3 := chordLog_le (squeeze d |X (τ + i) - X (τ + j)|)
      have h4 : 0 < log 2 := log_pos one_lt_two
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (chordLog (|X (τ + i) - X (τ + j)|))],
        by linarith [abs_nonneg (chordLog (|X (τ + i) - X (τ + j)|))]⟩
    · refine Continuous.intervalIntegrable (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j hj => ?_) _ _
      exact (h.continuous_chordLog_abs (Finset.ne_of_mem_erase hj).symm).abs.add continuous_const
    · refine Eventually.of_forall fun τ _ => tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun j hj => ?_
      have h1 := h.abs_sub_mem (Finset.ne_of_mem_erase hj).symm τ
      exact (hasDerivAt_chordLog h1.1 h1.2).continuousAt.tendsto.comp (tendsto_squeeze _)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with d hd using key d hd

/-- The sharp inequality for an arbitrary law, in terms of the inverse distribution function. -/
theorem law_inequality (h : IsInverseCDF N X u) (hN : 0 < N) (h0 : X 0 = 0)
    {P : Measure (Fin N → ℝ)} [IsProbabilityMeasure P]
    (hP : ∑ i, P.map (fun x => x i) = (volume.restrict (Ioc (0 : ℝ) N)).map X)
    (hne : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j)
    (hint : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, chordLog (x i - x j)) P) :
    (∫ p in (0 : ℝ)..N, log (u p)) - N * log (2 * π) ≤
      (∫ p in (0 : ℝ)..N, ∫ q in (0 : ℝ)..N, chordLog (X q - X p)) -
      ∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, chordLog (x i - x j) ∂P := by
  have h1 := h.comonotone_inequality hN
  have h2 := h.comonotone_le_energy hN h0 hP hne hint
  linarith

end IsInverseCDF

end LogGas

#print axioms LogGas.IsInverseCDF.law_inequality
#print axioms LogGas.IsInverseCDF.comonotone_le_energy
