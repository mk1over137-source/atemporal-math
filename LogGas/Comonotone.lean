/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import LogGas.Static
public import LogGas.Comparison

@[expose] public section

/-!
# The phase-shifted inequality for the comonotone law on the circle

`X` is the inverse of the distribution function of a continuous positive density of mass `N` on the
circle, `u = X'`.  Real variables only.
-/

open Set Filter Topology Real MeasureTheory intervalIntegral

namespace LogGas

/-! ### The kernel -/

/-- `log |2 sin (t / 2)|`, the logarithm of the chord between two points of the unit circle at angle
`t`.  (`Real.log` is even, and `Real.log 0 = 0`.) -/
noncomputable def chordLog (t : ℝ) : ℝ := log (2 * sin (t / 2))

/-- `1 / |2 sin (t / 2)| ^ 2 = 1 / (4 sin ^ 2 (t / 2))`. -/
noncomputable def chordInvSq (t : ℝ) : ℝ := 1 / (2 * sin (t / 2)) ^ 2

theorem chordLog_eq_log_norm (a b : ℝ) :
    chordLog (a - b) = log ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ := by
  have h : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      ((2 * sin ((a - b) / 2) : ℝ) : ℂ) * Complex.exp (((a + b) / 2 : ℝ) * Complex.I) *
        Complex.I := by
    push_cast
    rw [Complex.sin]
    have e1 : Complex.exp (a * Complex.I) = Complex.exp ((a - b) / 2 * Complex.I) *
        Complex.exp ((a + b) / 2 * Complex.I) := by rw [← Complex.exp_add]; ring_nf
    have e2 : Complex.exp (b * Complex.I) = Complex.exp (-((a - b) / 2) * Complex.I) *
        Complex.exp ((a + b) / 2 * Complex.I) := by rw [← Complex.exp_add]; ring_nf
    rw [e1, e2]
    linear_combination (Complex.exp ((a - b) / 2 * Complex.I) -
      Complex.exp (-((a - b) / 2) * Complex.I)) * Complex.exp ((a + b) / 2 * Complex.I) *
        Complex.I_mul_I
  rw [h, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, log_abs, chordLog]

@[simp] theorem chordLog_zero : chordLog 0 = 0 := by simp [chordLog]

theorem chordLog_neg (t : ℝ) : chordLog (-t) = chordLog t := by
  rw [chordLog, neg_div, sin_neg, mul_neg, log_neg_eq_log, chordLog]

theorem chordLog_sub_comm (a b : ℝ) : chordLog (a - b) = chordLog (b - a) := by
  rw [← neg_sub, chordLog_neg]

theorem chordLog_add_two_pi (t : ℝ) : chordLog (t + 2 * π) = chordLog t := by
  rw [chordLog, add_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), sin_add_pi, mul_neg,
    log_neg_eq_log, chordLog]

theorem chordLog_sub_two_pi (t : ℝ) : chordLog (t - 2 * π) = chordLog t := by
  rw [← chordLog_add_two_pi, sub_add_cancel]

theorem chordLog_le (t : ℝ) : chordLog t ≤ log 2 := by
  rw [chordLog, ← log_abs]
  rcases eq_or_ne |2 * sin (t / 2)| 0 with h | h
  · rw [h, log_zero]
    exact log_nonneg one_le_two
  · refine log_le_log (lt_of_le_of_ne (abs_nonneg _) h.symm) ?_
    rw [abs_mul, abs_two]
    linarith [abs_sin_le_one (t / 2)]

theorem chordInvSq_neg (t : ℝ) : chordInvSq (-t) = chordInvSq t := by
  rw [chordInvSq, neg_div, sin_neg, mul_neg, neg_sq, chordInvSq]

theorem chordInvSq_sub_comm (a b : ℝ) : chordInvSq (a - b) = chordInvSq (b - a) := by
  rw [← neg_sub, chordInvSq_neg]

theorem chordInvSq_add_two_pi (t : ℝ) : chordInvSq (t + 2 * π) = chordInvSq t := by
  rw [chordInvSq, add_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), sin_add_pi, mul_neg, neg_sq,
    chordInvSq]

theorem chordInvSq_sub_two_pi (t : ℝ) : chordInvSq (t - 2 * π) = chordInvSq t := by
  rw [← chordInvSq_add_two_pi, sub_add_cancel]

/-- The derivative of `chordLog`. -/
noncomputable def chordCot (t : ℝ) : ℝ := cos (t / 2) / (2 * sin (t / 2))

theorem hasDerivAt_chordLog {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * π) :
    HasDerivAt chordLog (chordCot t) t := by
  have hs := two_sin_half_pos h0 h1
  have h2 := (((hasDerivAt_id t).div_const 2).sin.const_mul 2).log hs.ne'
  refine HasDerivAt.congr_deriv (f := chordLog) h2 ?_
  simp only [id, chordCot]
  ring

theorem hasDerivAt_chordCot {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * π) :
    HasDerivAt chordCot (-chordInvSq t) t := by
  have hs := two_sin_half_pos h0 h1
  have h2 := (((hasDerivAt_id t).div_const 2).cos).div
    (((hasDerivAt_id t).div_const 2).sin.const_mul 2) hs.ne'
  refine HasDerivAt.congr_deriv (f := chordCot) h2 ?_
  simp only [id, chordInvSq]
  rw [← neg_div, div_left_inj₀ (by positivity)]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq (t / 2)

theorem continuousOn_chordLog : ContinuousOn chordLog (Ioo 0 (2 * π)) := fun _ ht =>
  (hasDerivAt_chordLog ht.1 ht.2).continuousAt.continuousWithinAt

theorem continuousOn_chordCot : ContinuousOn chordCot (Ioo 0 (2 * π)) := fun _ ht =>
  (hasDerivAt_chordCot ht.1 ht.2).continuousAt.continuousWithinAt

theorem continuousOn_chordInvSq : ContinuousOn chordInvSq (Ioo 0 (2 * π)) := by
  have h : Continuous fun t : ℝ => (2 * sin (t / 2)) ^ 2 := by fun_prop
  have h2 : ContinuousOn (fun t : ℝ => 1 / (2 * sin (t / 2)) ^ 2) (Ioo 0 (2 * π)) :=
    continuousOn_const.div h.continuousOn fun _ ht => pow_ne_zero 2 (two_sin_half_pos ht.1 ht.2).ne'
  exact h2

/-! ### General lemmas -/

/-- Differentiation under the integral sign for a jointly continuous derivative. -/
theorem hasDerivAt_integral_of_continuousOn {F F' : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {a₀ b c : ℝ} (ha₀ : a₀ ∈ U) (hF : ∀ a ∈ U, Continuous (F a))
    (hF' : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (U ×ˢ univ))
    (hd : ∀ a ∈ U, ∀ t, HasDerivAt (fun a => F a t) (F' a t) a) :
    HasDerivAt (fun a => ∫ t in b..c, F a t) (∫ t in b..c, F' a₀ t) a₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU a₀ ha₀
  have hsub : Metric.closedBall a₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hK : IsCompact (Metric.closedBall a₀ (ε / 2) ×ˢ uIcc b c) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF'.mono (prod_mono hsub (subset_univ _)))
  have hF'c : ∀ a ∈ U, Continuous (F' a) := fun a ha =>
    continuousOn_univ.1 (hF'.comp (Continuous.continuousOn (by fun_prop))
      fun t _ => ⟨ha, mem_univ t⟩ : ContinuousOn ((fun p : ℝ × ℝ => F' p.1 p.2) ∘ fun t => (a, t)) _)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Metric.closedBall_mem_nhds a₀ (half_pos hε)) ?_ ((hF a₀ ha₀).intervalIntegrable _ _)
    (hF'c a₀ ha₀).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hU.mem_nhds ha₀] with a ha using (hF a ha).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht a ha => hC (a, t) ⟨ha, uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall fun t _ a ha => hd a (hsub ha) t

/-- Jensen's inequality for `exp` on `[0, 1]`. -/
theorem exp_integral_le {f : ℝ → ℝ} (hf : Continuous f) :
    exp (∫ t in (0 : ℝ)..1, f t) ≤ ∫ t in (0 : ℝ)..1, exp (f t) := by
  set m := ∫ t in (0 : ℝ)..1, f t with hm
  have h1 : ∫ t in (0 : ℝ)..1, exp m * (1 + (f t - m)) = exp m := by
    have e1 : ∫ t in (0 : ℝ)..1, (f t - m) = 0 := by
      rw [integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const]
      simp [← hm]
    have e2 : IntervalIntegrable (fun t => f t - m) volume 0 1 :=
      (hf.sub continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, integral_add intervalIntegrable_const e2, e1]
    simp
  rw [← h1]
  refine integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
  calc exp m * (1 + (f t - m)) ≤ exp m * exp (f t - m) :=
        mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (f t - m)]) (exp_pos _).le
    _ = exp (f t) := by rw [← exp_add]; ring_nf

/-- `∑ i < N, ∫_0^1 g (t + i) dt = ∫_0^N g`. -/
theorem integral_sum_shift {g : ℝ → ℝ} (hg : Continuous g) (N : ℕ) :
    ∫ t in (0 : ℝ)..1, ∑ i : Fin N, g (t + i) = ∫ p in (0 : ℝ)..N, g p := by
  rw [intervalIntegral.integral_finsetSum
    fun i _ => (Continuous.intervalIntegrable (by fun_prop) _ _),
    Fin.sum_univ_eq_sum_range (fun i => ∫ t in (0 : ℝ)..1, g (t + i))]
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := fun k : ℕ => (k : ℝ)) (n := N) fun k _ => hg.intervalIntegrable _ _
  simp only [Nat.cast_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_comp_add_right]
  simp [add_comm]

/-- The sum of a periodic sequence over a period does not depend on the starting point. -/
theorem sum_range_shift {h : ℕ → ℝ} {N : ℕ} (hper : ∀ k, h (k + N) = h k) (i : ℕ) :
    ∑ j ∈ Finset.range N, h (i + j) = ∑ j ∈ Finset.range N, h j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have e1 := Finset.sum_range_succ (fun j => h (i + j)) N
    have e2 := Finset.sum_range_succ' (fun j => h (i + j)) N
    rw [e1] at e2
    simp only [add_zero, hper] at e2
    have e3 : ∀ j, h (i + 1 + j) = h (i + (j + 1)) := fun j => by ring_nf
    simp only [e3]
    linarith

/-! ### The inverse distribution function -/

/-- `X` is the inverse of the distribution function of a continuous positive density of mass `N` on
the circle `ℝ / 2πℤ`, and `u = X' = 1 / ρ(X)`. -/
structure IsInverseCDF (N : ℕ) (X u : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ p, HasDerivAt X (u p) p
  continuous_u : Continuous u
  pos : ∀ p, 0 < u p
  shift : ∀ p, X (p + N) = X p + 2 * π

/-- `∫_0^N log |2 sin ((X (p + a) - X p) / 2)| dp`. -/
noncomputable def shiftEnergy (N : ℕ) (X : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..N, chordLog (X (p + a) - X p)

namespace IsInverseCDF

variable {N : ℕ} {X u : ℝ → ℝ}

theorem continuous (h : IsInverseCDF N X u) : Continuous X :=
  continuous_iff_continuousAt.2 fun p => (h.hasDerivAt p).continuousAt

theorem strictMono (h : IsInverseCDF N X u) : StrictMono X :=
  strictMono_of_hasDerivAt_pos h.hasDerivAt h.pos

theorem u_shift (h : IsInverseCDF N X u) (p : ℝ) : u (p + N) = u p := by
  have h1 : HasDerivAt (fun p => X (p + N)) (u (p + N)) p := (h.hasDerivAt (p + N)).comp_add_const p N
  have h2 : HasDerivAt (fun p => X (p + N)) (u p) p := by
    simp only [h.shift]
    exact (h.hasDerivAt p).add_const _
  exact h1.unique h2

theorem sub_pos (h : IsInverseCDF N X u) {a : ℝ} (ha : 0 < a) (p : ℝ) : 0 < X (p + a) - X p :=
  _root_.sub_pos.2 (h.strictMono (by linarith))

theorem sub_lt (h : IsInverseCDF N X u) {a : ℝ} (ha : a < N) (p : ℝ) :
    X (p + a) - X p < 2 * π := by
  have := h.strictMono (show p + a < p + N by linarith)
  rw [h.shift] at this
  linarith

theorem continuous_chordLog (h : IsInverseCDF N X u) {a : ℝ} (h0 : 0 < a) (h1 : a < N) :
    Continuous fun p => chordLog (X (p + a) - X p) := by
  have hc := h.continuous
  exact continuousOn_chordLog.comp_continuous (by fun_prop) fun p => ⟨h.sub_pos h0 p, h.sub_lt h1 p⟩

/-- The integral over a period does not depend on the starting point. -/
theorem integral_shift (N : ℕ) {g : ℝ → ℝ} (hg : ∀ p, g (p + N) = g p) (a : ℝ) :
    ∫ p in (0 : ℝ)..N, g (p + a) = ∫ p in (0 : ℝ)..N, g p := by
  have hper : Function.Periodic g N := hg
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (N : ℝ) a]
  simpa using hper.intervalIntegral_add_eq a 0

theorem hasDerivAt_shiftEnergy (h : IsInverseCDF N X u) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) N) :
    HasDerivAt (shiftEnergy N X)
      (∫ p in (0 : ℝ)..N, chordCot (X p - X (p - a)) * u p) a := by
  have hc := h.continuous
  have hu := h.continuous_u
  have key := hasDerivAt_integral_of_continuousOn (b := 0) (c := N) isOpen_Ioo ha
    (F := fun a p => chordLog (X (p + a) - X p))
    (F' := fun a p => chordCot (X (p + a) - X p) * u (p + a))
    (fun a ha => h.continuous_chordLog ha.1 ha.2)
    (by
      refine ContinuousOn.mul (continuousOn_chordCot.comp (f := fun q : ℝ × ℝ =>
        X (q.2 + q.1) - X q.2) (by fun_prop) fun q hq => ?_) (by fun_prop)
      exact ⟨h.sub_pos hq.1.1 q.2, h.sub_lt hq.1.2 q.2⟩)
    (fun a ha p => (hasDerivAt_chordLog (h.sub_pos ha.1 p) (h.sub_lt ha.2 p)).comp (h₂ := chordLog) a
      (((h.hasDerivAt (p + a)).comp_const_add p a).sub_const _))
  refine key.congr_deriv ?_
  rw [← integral_shift N (g := fun p => chordCot (X p - X (p - a)) * u p) (fun p => ?_) a]
  · simp only [add_sub_cancel_right]
  · rw [h.u_shift, h.shift, show p + N - a = p - a + N by ring, h.shift, add_sub_add_right_eq_sub]

theorem hasDerivAt_shiftEnergy' (h : IsInverseCDF N X u) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) N) :
    HasDerivAt (fun a => ∫ p in (0 : ℝ)..N, chordCot (X p - X (p - a)) * u p)
      (-∫ p in (0 : ℝ)..N, u p * u (p + a) * chordInvSq (X p - X (p + a))) a := by
  have hc := h.continuous
  have hu := h.continuous_u
  have hpos : ∀ a : ℝ, 0 < a → ∀ p, 0 < X p - X (p - a) := fun a ha p => by
    have := h.sub_pos ha (p - a)
    rwa [sub_add_cancel] at this
  have hlt : ∀ a : ℝ, a < N → ∀ p, X p - X (p - a) < 2 * π := fun a ha p => by
    have := h.sub_lt ha (p - a)
    rwa [sub_add_cancel] at this
  have key := hasDerivAt_integral_of_continuousOn (b := 0) (c := N) isOpen_Ioo ha
    (F := fun a p => chordCot (X p - X (p - a)) * u p)
    (F' := fun a p => -chordInvSq (X p - X (p - a)) * u (p - a) * u p)
    (fun a ha => (continuousOn_chordCot.comp_continuous (f := fun p => X p - X (p - a))
      (by fun_prop) fun p => ⟨hpos a ha.1 p, hlt a ha.2 p⟩).mul hu)
    (by
      refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.neg
        (continuousOn_chordInvSq.comp (f := fun q : ℝ × ℝ => X q.2 - X (q.2 - q.1))
          (by fun_prop) fun q hq => ?_)) (by fun_prop)) (by fun_prop)
      exact ⟨hpos _ hq.1.1 q.2, hlt _ hq.1.2 q.2⟩)
    (fun a ha p => by
      have h1 : HasDerivAt (fun a => X p - X (p - a)) (u (p - a)) a := by
        have h2 := ((h.hasDerivAt (p - a)).comp_const_sub p a).const_sub (X p)
        simpa using h2
      exact ((hasDerivAt_chordCot (hpos a ha.1 p) (hlt a ha.2 p)).comp (h₂ := chordCot) a h1).mul_const _)
  refine key.congr_deriv ?_
  rw [← intervalIntegral.integral_neg,
    ← integral_shift N (g := fun p => -chordInvSq (X p - X (p - a)) * u (p - a) * u p) (fun p => ?_) a]
  · simp only [add_sub_cancel_right]
    refine intervalIntegral.integral_congr fun p _ => ?_
    simp only [chordInvSq_sub_comm (X p)]
    ring
  · rw [h.u_shift, h.shift, show p + N - a = p - a + N by ring, h.shift, h.u_shift,
      add_sub_add_right_eq_sub]

theorem shiftEnergy_zero : shiftEnergy N X 0 = 0 := by simp [shiftEnergy]

/-- Reflection symmetry. -/
theorem shiftEnergy_sub (h : IsInverseCDF N X u) (a : ℝ) :
    shiftEnergy N X (N - a) = shiftEnergy N X a := by
  rw [shiftEnergy, ← integral_shift N (fun p => ?_) a, shiftEnergy]
  · refine intervalIntegral.integral_congr fun p _ => ?_
    rw [show p + a + (N - a) = p + N by ring, h.shift, add_sub_right_comm, chordLog_add_two_pi,
      chordLog_sub_comm]
  · rw [show p + N + (N - a) = p + (N - a) + N by ring, h.shift, h.shift, add_sub_add_right_eq_sub]

/-! ### The Liouville inequality -/

/-- The function `e` of the proof:
`(2 / N) (∫ log u - ∑_{j < N} Φ(j + a) + ∑_{j < N} Φ(j))` with `Φ = shiftEnergy N X`. -/
noncomputable def phaseEnergy (N : ℕ) (X u : ℝ → ℝ) (a : ℝ) : ℝ :=
  2 / N * ((∫ p in (0 : ℝ)..N, log (u p)) - ∑ j ∈ Finset.range N, shiftEnergy N X (j + a) +
    ∑ j ∈ Finset.range N, shiftEnergy N X j)

theorem add_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {j : ℕ} (hj : j ∈ Finset.range N) :
    (j : ℝ) + a ∈ Ioo (0 : ℝ) N := by
  have h1 : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Finset.mem_range.1 hj
  push_cast at h1
  exact ⟨by have := ha.1; positivity, by linarith [ha.2]⟩

theorem interlaced (h : IsInverseCDF N X u) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    Interlaced (2 * π) (fun i : Fin N => X (t + i)) (fun j : Fin N => X (t + a + j)) where
  lt_same i := h.strictMono (by linarith [ha.1])
  lt_next i k hik := h.strictMono (by
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast hik
    push_cast at h1
    linarith [ha.2])
  lt_period i j := by
    rw [← h.shift]
    refine h.strictMono ?_
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast j.2
    have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    push_cast at h1
    linarith [ha.2]

/-- Relabelling: summing a kernel over all pairs is summing over the shifts. -/
theorem sum_sum_eq {G : ℝ → ℝ → ℝ} (hG : ∀ p q, G p (q + N) = G p q)
    (a t : ℝ) : ∑ i : Fin N, ∑ j : Fin N, G (t + i) (t + a + j) =
      ∑ i : Fin N, ∑ j ∈ Finset.range N, G (t + i) (t + i + (j + a)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => G (t + i) (t + a + j)),
    ← sum_range_shift (h := fun j : ℕ => G (t + i) (t + a + j)) (fun k => ?_) i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    congr 1
    ring
  · push_cast
    rw [← add_assoc, hG]

theorem two_mul_exp_le (h : IsInverseCDF N X u) (hN : 0 < N) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    2 * exp (phaseEnergy N X u a) ≤ 2 / N * ∑ j ∈ Finset.range N,
      ∫ p in (0 : ℝ)..N, u p * u (p + (j + a)) * chordInvSq (X p - X (p + (j + a))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := h.continuous
  have hu := h.continuous_u
  have hlu : Continuous fun p => log (u p) := hu.log fun p => (h.pos p).ne'
  -- the functions of one variable
  set L : ℝ → ℝ → ℝ := fun p q => chordLog (X p - X q) with hL
  have hLper : ∀ p q, L p (q + N) = L p q := fun p q => by
    simp only [hL, h.shift]
    rw [← sub_sub, chordLog_sub_two_pi]
  set K : ℝ → ℝ → ℝ := fun p q => u p * u q * chordInvSq (X p - X q) with hK
  have hKper : ∀ p q, K p (q + N) = K p q := fun p q => by
    simp only [hK, h.shift, h.u_shift]
    rw [← sub_sub, chordInvSq_sub_two_pi]
  have hLs : ∀ p b, L p (p + b) = chordLog (X (p + b) - X p) := fun p b => chordLog_sub_comm _ _
  have hKs : ∀ p b, K p (p + b) = u p * u (p + b) * chordInvSq (X (p + b) - X p) := fun p b => by
    simp only [hK]
    rw [chordInvSq_sub_comm]
  have hLc : ∀ b ∈ Ioo (0 : ℝ) N, Continuous fun p => L p (p + b) := fun b hb => by
    simp only [hLs]
    exact h.continuous_chordLog hb.1 hb.2
  have hKc : ∀ b ∈ Ioo (0 : ℝ) N, Continuous fun p => K p (p + b) := fun b hb => by
    simp only [hKs]
    have hc1 : Continuous fun p => u p * u (p + b) := by fun_prop
    refine hc1.mul ?_
    exact continuousOn_chordInvSq.comp_continuous (by fun_prop)
      fun p => ⟨h.sub_pos hb.1 p, h.sub_lt hb.2 p⟩
  have hL0 : ∀ j ∈ Finset.range N, Continuous fun p => L p (p + (j + 0 : ℝ)) := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hL] using continuous_const
    · rw [add_zero]
      exact hLc j ⟨by exact_mod_cast hj0, by exact_mod_cast Finset.mem_range.1 hj⟩
  have hLa : ∀ j ∈ Finset.range N, Continuous fun p => L p (p + (j + a)) := fun j hj =>
    hLc _ (add_mem_Ioo ha hj)
  have hKa : ∀ j ∈ Finset.range N, Continuous fun p => K p (p + (j + a)) := fun j hj =>
    hKc _ (add_mem_Ioo ha hj)
  -- the static bound at time `t`
  set g : ℝ → ℝ := fun p => log (u p) with hg
  set A : ℝ → ℝ := fun p => ∑ j ∈ Finset.range N, L p (p + (j + a)) with hA
  set B : ℝ → ℝ := fun p => ∑ j ∈ Finset.range N, L p (p + (j + 0)) with hB
  set C : ℝ → ℝ := fun p => ∑ j ∈ Finset.range N, K p (p + (j + a)) with hC
  have hAc : Continuous A := continuous_finsetSum _ hLa
  have hBc : Continuous B := continuous_finsetSum _ hL0
  have hCc : Continuous C := continuous_finsetSum _ hKa
  set E : ℝ → ℝ := fun t => (∑ i : Fin N, (g (t + i) + g (t + i + a) - 2 * A (t + i) + B (t + i) +
    B (t + i + a))) / N with hE
  have hEc : Continuous E := by
    refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
    fun_prop
  have hstatic : ∀ t, N * exp (E t) ≤ ∑ i : Fin N, C (t + i) := by
    intro t
    have key := circle_static_bound hN (h.interlaced ha t) (u := fun i : Fin N => u (t + i))
      (v := fun j : Fin N => u (t + a + j)) (fun _ => h.pos _) (fun _ => h.pos _)
    have e1 : ∑ i : Fin N, ∑ j : Fin N, u (t + i) * u (t + a + j) *
        (1 / (2 * sin ((X (t + i) - X (t + a + j)) / 2)) ^ 2) = ∑ i : Fin N, C (t + i) :=
      sum_sum_eq hKper a t
    have e2 : ∑ i : Fin N, ∑ j : Fin N, log (2 * sin ((X (t + i) - X (t + a + j)) / 2)) =
        ∑ i : Fin N, A (t + i) := sum_sum_eq hLper a t
    have e3 : ∀ s, ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        log (2 * sin ((X (s + i) - X (s + k)) / 2)) = ∑ i : Fin N, B (s + i) := by
      intro s
      have := sum_sum_eq hLper 0 s
      simp only [add_zero s] at this
      rw [hB, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp [hL, chordLog]
    rw [e1, e2, e3 t, e3 (t + a)] at key
    refine le_of_eq_of_le ?_ key
    simp only [hE, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hg]
    have e4 : ∀ i : Fin N, t + i + a = t + a + i := fun i => add_right_comm _ _ _
    simp only [e4]
    congr 3
    ring
  -- integrate over `t`
  have hgp : ∀ p, g (p + N) = g p := fun p => by simp only [hg, h.u_shift]
  have hBp : ∀ p, B (p + N) = B p := fun p => by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hL]
    rw [show p + N + (j + 0 : ℝ) = p + (j + 0) + N by ring, h.shift, h.shift,
      add_sub_add_right_eq_sub]
  have hI : ∫ t in (0 : ℝ)..1, E t = phaseEnergy N X u a := by
    have e0 : ∫ t in (0 : ℝ)..1, E t = (∫ p in (0 : ℝ)..N, (g p + g (p + a) - 2 * A p + B p +
        B (p + a))) / N := by
      rw [← integral_sum_shift (by fun_prop) N, ← intervalIntegral.integral_div]
    have eA : ∫ p in (0 : ℝ)..N, A p = ∑ j ∈ Finset.range N, shiftEnergy N X (j + a) := by
      rw [intervalIntegral.integral_finsetSum fun j hj => (hLa j hj).intervalIntegrable _ _]
      simp only [hLs, shiftEnergy]
    have eB : ∫ p in (0 : ℝ)..N, B p = ∑ j ∈ Finset.range N, shiftEnergy N X j := by
      rw [intervalIntegral.integral_finsetSum fun j hj => (hL0 j hj).intervalIntegrable _ _]
      simp only [hLs, shiftEnergy, add_zero]
    have i1 : IntervalIntegrable g volume 0 N := hlu.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun p => g (p + a)) volume 0 N :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i3 : IntervalIntegrable (fun p => 2 * A p) volume 0 N :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i4 : IntervalIntegrable B volume 0 N := hBc.intervalIntegrable _ _
    have i5 : IntervalIntegrable (fun p => B (p + a)) volume 0 N :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [e0, intervalIntegral.integral_add (((i1.add i2).sub i3).add i4) i5,
      intervalIntegral.integral_add ((i1.add i2).sub i3) i4,
      intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      integral_shift N hgp a, integral_shift N hBp a, intervalIntegral.integral_const_mul, eA, eB,
      phaseEnergy]
    ring
  have hJ : ∫ t in (0 : ℝ)..1, ∑ i : Fin N, C (t + i) = ∑ j ∈ Finset.range N,
      ∫ p in (0 : ℝ)..N, u p * u (p + (j + a)) * chordInvSq (X p - X (p + (j + a))) := by
    rw [integral_sum_shift hCc,
      intervalIntegral.integral_finsetSum fun j hj => (hKa j hj).intervalIntegrable _ _]
  have h1 : N * exp (phaseEnergy N X u a) ≤ ∫ t in (0 : ℝ)..1, ∑ i : Fin N, C (t + i) := by
    rw [← hI]
    refine (mul_le_mul_of_nonneg_left (exp_integral_le hEc) hN'.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (continuous_finsetSum _ fun i _ => by fun_prop) _ _)
      fun t _ => hstatic t
  rw [hJ] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hN']
  linarith

end IsInverseCDF

end LogGas

#print axioms LogGas.IsInverseCDF.two_mul_exp_le
