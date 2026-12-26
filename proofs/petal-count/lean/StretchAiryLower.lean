/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAiryLowerScale
import StretchAiryLowerStep

/-!
# The lower bound for the stage sum from a subsolution

The main result `lower_of_sub` says: a strict subsolution `g` for the rate `lam` gives, for every
`ε > 0`, the lower bound `c * 27 ^ n * n! * exp (-(lam + ε) * airyScale * n ^ (1/3))` for the stage
sum `stageCount 0 1 n`, with a constant `c > 0` that does not depend on `n`. With `lam` close to
`2.338...`, the absolute value of the largest zero of the Airy function, this is the lower half of
the exact constant of the stretched exponential.

The proof compares the number of ways to finish the walk of `StretchLowerWalk` with the potential
`exp (lam * gain s) * g (v / scale s) * (1 - penalty s * (j * p))` by induction over the states.
-/

namespace Stretched.Lower

open StretchLower PetalUpper

/-- The strength of the penalty after `s` steps, multiplied by `3 / 2`. -/
noncomputable def penalty (s : ℕ) : ℝ := 3 / (4 * (s + 1))

theorem penalty_pos (s : ℕ) : 0 < penalty s := by
  unfold penalty
  positivity

theorem penalty_succ_le (s : ℕ) : penalty (s + 1) ≤ penalty s := by
  unfold penalty
  push_cast
  gcongr
  linarith

/-- The true penalty of an insertion, together with the corrector at the next state, is at most
the penalty that `step_of_sub` allows. Here `t` is the number of pairs, and `3 t + 1 = s + v`. -/
theorem weight_le {s : ℕ} {t j p : ℝ} (ht : 3 * t + 1 = s + (j + p)) (hj : 0 ≤ j) (hp : 1 ≤ p) :
    1 - penalty s * ((j + 1) * (p + 3)) ≤
      (1 - (j + 1) / (2 * (t + 1))) * (1 - penalty (s + 1) * ((j + 1) * (p + 1))) := by
  have hc := penalty_pos s
  have ht0 : 0 < t + 1 := by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  have h1 : (j + 1) / (2 * (t + 1)) ≤ penalty s * ((j + 1) * 2) := by
    rw [penalty, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ j + 1) (by linarith : 0 ≤ j + p + 1)]
  have h2 : penalty (s + 1) * ((j + 1) * (p + 1)) ≤ penalty s * ((j + 1) * (p + 1)) := by
    gcongr
    exact penalty_succ_le s
  have h3 : 0 ≤ (j + 1) / (2 * (t + 1)) := by positivity
  have h4 : 0 ≤ penalty (s + 1) * ((j + 1) * (p + 1)) := by
    have := penalty_pos (s + 1)
    positivity
  nlinarith [mul_nonneg h3 h4]

/-! ## The induction over the states -/

/-- The potential of a state with `j` pairs in the current stage and `p` open slots after `s`
steps, for a scale `l` and a weight `E`. -/
noncomputable def potential (g : ℝ → ℝ) (l E : ℕ → ℝ) (s : ℕ) (j p : ℝ) : ℝ :=
  E s * (g ((j + p) / l s) * (1 - penalty s * (j * p)))

/-- If the potential satisfies the one step inequality from the step `s₀` on, and is small
enough at the end, then it bounds the weighted number of ways to finish from below. The
normalization is `27 ^ r * (n! / t!) * (3 / 2) ^ v` for a state with `t` pairs, `r = n - t`
remaining pairs and the queue width `v`. -/
theorem refined_ge_potential {g : ℝ → ℝ} (hg0 : g 0 = 0) {l E : ℕ → ℝ} (hE : ∀ s, 0 < E s)
    {n s₀ : ℕ} {D : ℝ} (hD0 : 0 ≤ D)
    (hstep : ∀ (s : ℕ) (j p : ℝ), s₀ ≤ s → s ≤ 3 * n → 0 ≤ j → 1 ≤ p → 0 < g ((j + p) / l s) →
      penalty s * ((j + 1) * (p + 3)) ≤ 1 / 2 ∧
      potential g l E s j p ≤ E (s + 1) *
        (2 / 3 * ((1 - penalty s * (j * (p - 1))) * g ((j + p - 1) / l (s + 1))) +
          1 / 3 * ((1 - penalty s * ((j + 1) * (p + 3))) * g ((j + p + 2) / l (s + 1)))))
    (hend : ∀ (s : ℕ) (j p : ℕ), s₀ ≤ s → s + (j + p) = 3 * n + 1 → 0 < g ((j + p) / l s) →
      (3 / 2) ^ (j + p) * potential g l E s j p * D ≤ 1)
    (m j p r s : ℕ) (hn : m + j + r = n) (hs : 3 * (m + j) + 1 = s + (j + p)) (hs₀ : s₀ ≤ s)
    (hpos : 0 < g ((j + p) / l s)) :
    27 ^ r * ((n.factorial : ℝ) / (m + j).factorial) * (3 / 2) ^ (j + p) *
      potential g l E s j p * D ≤ refined m j p r := by
  match r, p with
  | 0, p =>
    rw [add_zero] at hn
    have hne : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [refined_zero, hn, div_self hne, pow_zero, one_mul, one_mul, Nat.cast_one]
    exact hend s j p hs₀ (by omega) hpos
  | r + 1, 0 =>
    match j with
    | 0 => simp [hg0] at hpos
    | j + 1 =>
      have h := refined_ge_potential hg0 hE hD0 hstep hend (m + (j + 1)) 0 (j + 1) (r + 1) s
        (by omega) (by omega) hs₀ (by simpa using hpos)
      rw [refined_start, ← refined_no_slot] at h
      simpa [potential] using h
  | r + 1, p + 1 =>
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
    push_cast at hpos
    obtain ⟨hhalf, hst⟩ := hstep s j (p + 1) hs₀ (by omega) hj0 (by linarith) hpos
    have ht : 3 * ((m:ℝ) + j) + 1 = s + (j + (p + 1)) := by exact_mod_cast hs
    have hw := weight_le ht hj0 (by linarith)
    have hE' := hE (s + 1)
    have hc := penalty_pos s
    have hc' := penalty_pos (s + 1)
    have hcc := penalty_succ_le s
    have hf : (((m + j + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + j + 1) * (m + j).factorial := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hf0 : (0 : ℝ) < (m + j).factorial := by positivity
    set Q : ℝ := 27 ^ (r + 1) * ((n.factorial : ℝ) / (m + j).factorial) *
      (3 / 2) ^ (j + (p + 1)) * D with hQ
    have hQ0 : 0 ≤ Q := by positivity
    -- closing the slot
    have hclose : Q * (E (s + 1) * (2 / 3 * ((1 - penalty s * (j * (p + 1 - 1))) *
        g ((j + (p + 1) - 1) / l (s + 1))))) ≤ refined m j p (r + 1) := by
      rw [show (p:ℝ) + 1 - 1 = p by ring, show (j:ℝ) + (p + 1) - 1 = j + p by ring]
      have h0 : 0 ≤ 1 - penalty s * ((j:ℝ) * p) := by
        have : penalty s * ((j:ℝ) * p) ≤ penalty s * ((j + 1) * (p + 1 + 3)) := by
          gcongr <;> linarith
        linarith
      rcases le_or_gt (g (((j:ℝ) + p) / l (s + 1))) 0 with hg | hg
      · refine le_trans (mul_nonpos_of_nonneg_of_nonpos hQ0 ?_) (Nat.cast_nonneg _)
        have := mul_nonpos_of_nonneg_of_nonpos h0 hg
        exact mul_nonpos_of_nonneg_of_nonpos hE'.le (by linarith)
      · have h := refined_ge_potential hg0 hE hD0 hstep hend m j p (r + 1) (s + 1)
          (by omega) (by omega) (by omega) hg
        refine le_trans ?_ h
        calc _ ≤ Q * (E (s + 1) * (2 / 3 * ((1 - penalty (s + 1) * ((j:ℝ) * p)) *
              g (((j:ℝ) + p) / l (s + 1))))) := by gcongr
          _ = _ := by
              rw [potential, hQ, ← add_assoc j p 1, pow_succ _ (j + p)]
              ring
    -- inserting a pair
    have hinsert : Q * (E (s + 1) * (1 / 3 * ((1 - penalty s * ((j + 1) * (p + 1 + 3))) *
        g ((j + (p + 1) + 2) / l (s + 1))))) ≤
          2 * (2 * m + j + 1) * (refined m (j + 1) (p + 2) r : ℝ) := by
      have ecast : (j:ℝ) + (p + 1) + 2 = ((j + 1 : ℕ) : ℝ) + ((p + 2 : ℕ) : ℝ) := by
        push_cast
        ring
      rcases le_or_gt (g (((j:ℝ) + (p + 1) + 2) / l (s + 1))) 0 with hg | hg
      · refine le_trans (mul_nonpos_of_nonneg_of_nonpos hQ0 ?_) (by positivity)
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith :
          0 ≤ 1 - penalty s * (((j:ℝ) + 1) * (p + 1 + 3))) hg
        exact mul_nonpos_of_nonneg_of_nonpos hE'.le (by linarith)
      · have h := refined_ge_potential hg0 hE hD0 hstep hend m (j + 1) (p + 2) r (s + 1)
          (by omega) (by omega) (by omega) (by rwa [ecast] at hg)
        calc _ ≤ Q * (E (s + 1) * (1 / 3 * ((1 - ((j:ℝ) + 1) / (2 * (m + j + 1))) *
              (1 - penalty (s + 1) * ((j + 1) * (p + 1 + 1))) *
                g ((j + (p + 1) + 2) / l (s + 1))))) := by gcongr
          _ = 2 * (2 * m + j + 1) * (27 ^ r * ((n.factorial : ℝ) / (m + (j + 1)).factorial) *
              (3 / 2) ^ (j + 1 + (p + 2)) *
                potential g l E (s + 1) (j + 1 : ℕ) (p + 2 : ℕ) * D) := by
              rw [potential, ← ecast, hQ, ← add_assoc m j 1, hf,
                show j + 1 + (p + 2) = j + (p + 1) + 2 by omega, pow_add _ (j + (p + 1)) 2]
              push_cast
              field_simp
              ring
          _ ≤ _ := by gcongr
    rw [refined_step]
    calc _ = Q * potential g l E s j (p + 1) := by
          rw [hQ]
          push_cast
          ring
      _ ≤ Q * _ := mul_le_mul_of_nonneg_left hst hQ0
      _ ≤ _ := by
          push_cast
          linarith
termination_by (r, j + p, j)

/-! ## The two ends of the walk -/

/-- At the end the scale is so small that the width of the queue is bounded. -/
theorem width_le {X Θ a v : ℝ} (hX : 0 < X) (hΘ : 0 < Θ) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (h : v ≤ X * cbrt (Θ * (v + 1 + a))) : v ≤ X ^ 3 * Θ * (2 + a) + 1 := by
  rcases le_or_gt v 1 with h1 | h1
  · have : 0 ≤ X ^ 3 * Θ * (2 + a) := by positivity
    linarith
  · have h2 : v ^ 3 ≤ X ^ 3 * Θ * (2 + a) * v := by
      calc v ^ 3 ≤ (X * cbrt (Θ * (v + 1 + a))) ^ 3 := by gcongr
        _ = X ^ 3 * Θ * (v + 1 + a) := by
            rw [mul_pow, cbrt_cube (by positivity), mul_assoc]
        _ ≤ X ^ 3 * Θ * ((2 + a) * v) := by
            gcongr
            nlinarith
        _ = _ := by ring
    have h3 : v ^ 2 ≤ X ^ 3 * Θ * (2 + a) :=
      le_of_mul_le_mul_right (by linarith [show v ^ 2 * v = v ^ 3 by ring])
        (by linarith : 0 < v)
    nlinarith

/-- The exponent of the bound: with `Θ = τ ^ 3` the shrinking part of the scale costs at most
`ε * airyScale * n ^ (1/3)`. -/
theorem exponent_le {lam ε τ x : ℝ} (hlam : 0 < lam) (hτ : 1 ≤ τ)
    (h : 6 * lam ≤ ε * airyScale * τ) (hx : 0 ≤ x) :
    lam * (3 / τ ^ 3 * cbrt (τ ^ 3 * (3 * x + 2)) + 3 / 4 * cbrt (4 * (3 * x + 1))) ≤
      (lam + ε) * airyScale * cbrt x + 15 / 2 * lam := by
  have hτ0 : 0 < τ := by linarith
  have hy := cbrt_nonneg hx
  have h2 : cbrt 8 = 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num]
    exact cbrt_pow (by norm_num)
  have h3 : cbrt (3 * x + 2) ≤ 2 * cbrt x + 2 := by
    calc cbrt (3 * x + 2) ≤ cbrt (8 * x + 8) := cbrt_mono (by positivity) (by linarith)
      _ ≤ cbrt (8 * x) + cbrt 8 := cbrt_add_le (by positivity) (by norm_num)
      _ = _ := by rw [cbrt_mul (by norm_num) hx, h2]
  have h4 : 3 / 4 * cbrt (4 * (3 * x + 1)) ≤ airyScale * cbrt x + 3 / 2 := by
    have h5 := cbrt_add_le (x := 4 * (3 * x)) (y := 4) (by positivity) (by norm_num)
    have h6 : cbrt 4 ≤ 2 := h2 ▸ cbrt_mono (by norm_num) (by norm_num)
    rw [← airyScale_eq hx, show 4 * (3 * x + 1) = 4 * (3 * x) + 4 by ring]
    linarith
  have h7 : lam * (3 / τ ^ 3 * cbrt (τ ^ 3 * (3 * x + 2))) ≤
      ε * airyScale * cbrt x + 6 * lam := by
    have h8 : 3 * lam / τ ^ 2 ≤ 3 * lam := div_le_self (by positivity) (one_le_pow₀ hτ)
    have h9 : 6 * lam / τ ^ 2 ≤ ε * airyScale := by
      calc 6 * lam / τ ^ 2 ≤ 6 * lam / τ := by
            gcongr
            nlinarith
        _ ≤ _ := (div_le_iff₀ hτ0).mpr h
    calc lam * (3 / τ ^ 3 * cbrt (τ ^ 3 * (3 * x + 2))) =
          3 * lam / τ ^ 2 * cbrt (3 * x + 2) := by
          rw [cbrt_mul (by positivity) (by positivity), cbrt_pow hτ0.le]
          field_simp
      _ ≤ 3 * lam / τ ^ 2 * (2 * cbrt x + 2) := by gcongr
      _ = 6 * lam / τ ^ 2 * cbrt x + 3 * lam / τ ^ 2 * 2 := by ring
      _ ≤ ε * airyScale * cbrt x + 3 * lam * 2 := by gcongr
      _ = _ := by ring
  linarith [mul_le_mul_of_nonneg_left h4 hlam.le]

/-- The one step inequality for the scale and the weight that are used in the proof. -/
theorem potential_step_of_sub {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ} (hg : Sub lam g) {Θ : ℝ}
    (hΘ : 4 ≤ Θ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (n s₀ s : ℕ) (j p : ℝ), Λ ≤ cbrt s₀ → s₀ ≤ s → s ≤ 3 * n → 0 ≤ j → 1 ≤ p →
      0 < g ((j + p) / scale Θ (3 * n + 2 + s₀) s) →
      penalty s * ((j + 1) * (p + 3)) ≤ 1 / 2 ∧
      potential g (scale Θ (3 * n + 2 + s₀)) (fun i => Real.exp (lam * gain Θ (3 * n + 2 + s₀) i))
          s j p ≤ Real.exp (lam * gain Θ (3 * n + 2 + s₀) (s + 1)) *
        (2 / 3 * ((1 - penalty s * (j * (p - 1))) *
            g ((j + p - 1) / scale Θ (3 * n + 2 + s₀) (s + 1))) +
          1 / 3 * ((1 - penalty s * ((j + 1) * (p + 3))) *
            g ((j + p + 2) / scale Θ (3 * n + 2 + s₀) (s + 1)))) := by
  have hΘ0 : 0 < Θ := by linarith
  obtain ⟨Λ, hΛ, hstep⟩ := step_of_sub hlam hg hΘ0.le
  refine ⟨Λ, by linarith, fun n s₀ s j p hs₀ hs hsn hj hp hpos => ?_⟩
  have hs' : (s₀:ℝ) ≤ s := by exact_mod_cast hs
  have hsn' : (s:ℝ) ≤ 3 * n := by exact_mod_cast hsn
  have hs0 : (0:ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  set N : ℝ := 3 * n + 2 + s₀
  have hN : (s:ℝ) + 1 ≤ N := by linarith
  have hl : Λ ≤ scale Θ N s :=
    hs₀.trans (le_scale (by linarith) hs0 hs' (by linarith))
  have hcube : penalty s * scale Θ N s ^ 3 ≤ 3 := by
    calc penalty s * scale Θ N s ^ 3 ≤ penalty s * (4 * (s + 1)) := by
          gcongr
          · exact (penalty_pos s).le
          · exact scale_cube_le hΘ0 (by linarith)
      _ = 3 := by
          unfold penalty
          field_simp
  obtain ⟨hhalf, h⟩ := hstep _ _ _ j p hl (scale_diff hΘ hN) (penalty_pos s).le hcube hj hp hpos
  refine ⟨hhalf, ?_⟩
  have h0 : 0 ≤ 1 - penalty s * (j * p) := by
    have : penalty s * (j * p) ≤ penalty s * ((j + 1) * (p + 3)) := by
      have := penalty_pos s
      gcongr <;> linarith
    linarith
  have hgain := mul_le_mul_of_nonneg_left (gain_step hΘ0 hN) hlam.le
  simp only [potential]
  calc _ ≤ Real.exp (lam * gain Θ N (s + 1)) * Real.exp (-(lam * (1 / scale Θ N s) ^ 2)) *
        (g ((j + p) / scale Θ N s) * (1 - penalty s * (j * p))) := by
        rw [← Real.exp_add]
        gcongr
        linarith
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr

/-! ## The conclusion -/

theorem airyScale_pos : 0 < airyScale := by
  unfold airyScale
  positivity

/-- The bound for all large `n`. -/
theorem lower_of_sub_large {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ} (hg : Sub lam g) {ε : ℝ}
    (hε : 0 < ε) : ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n : ℕ, n₀ ≤ n →
      c * 27 ^ n * n.factorial * Real.exp (-((lam + ε) * airyScale * cbrt n)) ≤
        stageCount 0 1 n := by
  have hK := airyScale_pos
  -- the parameters
  obtain ⟨X, hX, hXg, x, hx0, hxX, hgx⟩ := hg.bounded
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 2 + 6 * lam / (ε * airyScale) := ⟨_, rfl⟩
  have hτ2 : 2 ≤ τ := by
    have : 0 ≤ 6 * lam / (ε * airyScale) := by positivity
    linarith
  have hτ' : 6 * lam ≤ ε * airyScale * τ := by
    rw [hτ, mul_add, mul_div_cancel₀ _ (by positivity)]
    have : 0 ≤ ε * airyScale * 2 := by positivity
    linarith
  have hΘ : 4 ≤ τ ^ 3 := by
    have := pow_le_pow_left₀ zero_le_two hτ2 3
    linarith
  have hΘ0 : 0 < τ ^ 3 := by linarith
  obtain ⟨Λ, hΛ0, hstep⟩ := potential_step_of_sub hlam hg hΘ
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.mp
    (hg.smooth.continuous.continuousAt.eventually (lt_mem_nhds hgx))
  obtain ⟨s₀, t₀, v₀, hst, hv1, hv2, hs₀, hx1, hx2⟩ :=
    exists_start (lt_min hδ hx0) (min_le_right δ x) hΛ0
  obtain ⟨m, j, p, hm, hj, hreach⟩ := exists_reachable s₀ t₀ v₀ hst hv1 hv2
  obtain ⟨M, hM, hbd⟩ := taylor_bounds hg.smooth 0 X
  obtain ⟨V, hV⟩ := exists_nat_ge (X ^ 3 * τ ^ 3 * (2 + s₀) + 1)
  have hW : 0 < (3 / 2) ^ V * M := by positivity
  have hγ : 0 < g (v₀ / cbrt (4 * (s₀ + 1))) := by
    refine hδg ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [min_le_left δ x]
  set γ := g (v₀ / cbrt (4 * (s₀ + 1))) with hγdef
  refine ⟨1 / 27 ^ t₀ * (1 / t₀.factorial) * (3 / 2) ^ v₀ * (γ * (1 / 2)) *
    (Real.exp (-(15 / 2 * lam)) / ((3 / 2) ^ V * M)), t₀, by positivity, fun n hn => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  set n := t₀ + r with hndef
  set N : ℝ := 3 * n + 2 + s₀ with hN
  set D := Real.exp (-(lam * (3 / 4 * cbrt (4 * (3 * n + 1))))) / ((3 / 2) ^ V * M) with hD
  have hD0 : 0 < D := by positivity
  have hs0 : (0:ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  -- the scale at the beginning
  have hl₀ : scale (τ ^ 3) N s₀ = cbrt (4 * (s₀ + 1)) := by
    refine min_eq_left (cbrt_mono (by positivity) ?_)
    have h1 : (s₀:ℝ) ≤ 3 * n := by
      have : s₀ ≤ 3 * n := by omega
      exact_mod_cast this
    rw [show N - s₀ = 3 * n + 2 by rw [hN]; ring]
    calc 4 * ((s₀:ℝ) + 1) ≤ 4 * (3 * n + 2) := by linarith
      _ ≤ _ := by gcongr
  have hjv : (j:ℝ) + ((p + 1 : ℕ) : ℝ) = v₀ := by exact_mod_cast hj
  have hpos : 0 < g (((j:ℝ) + ((p + 1 : ℕ) : ℝ)) / scale (τ ^ 3) N s₀) := by
    rwa [hjv, hl₀]
  -- the comparison for all states
  have hmain := refined_ge_potential hg.zero (l := scale (τ ^ 3) N)
    (E := fun i => Real.exp (lam * gain (τ ^ 3) N i)) (fun _ => Real.exp_pos _) (n := n)
    (s₀ := s₀) hD0.le (fun s j p h1 h2 h3 h4 h5 => hstep n s₀ s j p hs₀ h1 h2 h3 h4 h5) ?_
    m j (p + 1) r s₀ (by omega) (by omega) le_rfl hpos
  · refine le_trans ?_ (hmain.trans ?_)
    · have hhalf : (1:ℝ) / 2 ≤ 1 - penalty s₀ * (j * ((p + 1 : ℕ) : ℝ)) := by
        have h1 := (hstep n s₀ s₀ j ((p + 1 : ℕ) : ℝ) hs₀ le_rfl (by omega) (Nat.cast_nonneg j)
          (by push_cast; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]) hpos).1
        have h2 : penalty s₀ * ((j:ℝ) * ((p + 1 : ℕ) : ℝ)) ≤
            penalty s₀ * ((j + 1) * (((p + 1 : ℕ) : ℝ) + 3)) := by
          have := penalty_pos s₀
          gcongr <;> linarith
        linarith
      have hexp : Real.exp (-((lam + ε) * airyScale * cbrt n)) * Real.exp (-(15 / 2 * lam)) ≤
          Real.exp (lam * gain (τ ^ 3) N s₀) *
            Real.exp (-(lam * (3 / 4 * cbrt (4 * (3 * n + 1))))) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h1 := exponent_le (x := (n:ℝ)) hlam (by linarith) hτ' (Nat.cast_nonneg n)
        have h2 : 0 ≤ lam * (3 / 4 * cbrt (4 * s₀)) := by
          have := cbrt_nonneg (x := 4 * (s₀:ℝ)) (by positivity)
          positivity
        rw [gain, show N - s₀ = 3 * n + 2 by rw [hN]; ring]
        linarith
      have h27 : (27:ℝ) ^ n = 27 ^ t₀ * 27 ^ r := by rw [hndef, pow_add]
      rw [potential, hjv, hl₀, ← hγdef, hm, hj, h27, hD]
      calc _ = 27 ^ r * ((n.factorial : ℝ) / t₀.factorial) * (3 / 2) ^ v₀ * (γ * (1 / 2)) *
            (Real.exp (-((lam + ε) * airyScale * cbrt n)) * Real.exp (-(15 / 2 * lam))) /
              ((3 / 2) ^ V * M) := by
            field_simp
        _ ≤ 27 ^ r * ((n.factorial : ℝ) / t₀.factorial) * (3 / 2) ^ v₀ *
            (γ * (1 - penalty s₀ * (j * ((p + 1 : ℕ) : ℝ)))) *
            (Real.exp (lam * gain (τ ^ 3) N s₀) *
              Real.exp (-(lam * (3 / 4 * cbrt (4 * (3 * n + 1)))))) / ((3 / 2) ^ V * M) := by
            gcongr
        _ = _ := by ring
    · rw [← refined_start 0 1 n]
      exact_mod_cast hreach r
  · -- the end of the walk
    intro s j p hs hend hpos'
    have hv0 : (0:ℝ) ≤ (j:ℝ) + p := by positivity
    have hsv : (s:ℝ) + (j + p) = 3 * n + 1 := by exact_mod_cast hend
    have hNs : N - s = j + p + 1 + s₀ := by rw [hN]; linarith
    have hl : 0 < scale (τ ^ 3) N s := scale_pos hΘ0 (by linarith)
    have hxl : ((j:ℝ) + p) / scale (τ ^ 3) N s < X :=
      not_le.mp fun h => not_lt.mpr (hXg _ h) hpos'
    have hv : (j:ℝ) + p ≤ V := by
      refine (width_le hX hΘ0 hs0 hv0 ?_).trans hV
      calc (j:ℝ) + p ≤ X * scale (τ ^ 3) N s := ((div_lt_iff₀ hl).mp hxl).le
        _ ≤ _ := by
            gcongr
            rw [← hNs]
            exact min_le_right _ _
    have hvV : j + p ≤ V := by exact_mod_cast hv
    have hgM : g (((j:ℝ) + p) / scale (τ ^ 3) N s) ≤ M :=
      (le_abs_self _).trans (hbd _ ⟨by positivity, hxl.le⟩).1
    have hw : 1 - penalty s * ((j:ℝ) * p) ≤ 1 := by
      have := penalty_pos s
      linarith [show 0 ≤ penalty s * ((j:ℝ) * p) by positivity]
    have hE : Real.exp (lam * gain (τ ^ 3) N s) ≤
        Real.exp (lam * (3 / 4 * cbrt (4 * (3 * n + 1)))) := by
      have h1 : cbrt (4 * s) ≤ cbrt (4 * (3 * n + 1)) := cbrt_mono (by positivity) (by linarith)
      have h2 : 0 ≤ 3 / τ ^ 3 * cbrt (τ ^ 3 * (N - s)) := by
        have := cbrt_nonneg (x := τ ^ 3 * (N - s)) (by rw [hNs]; positivity)
        positivity
      gcongr
      rw [gain]
      linarith
    have hgw : g (((j:ℝ) + p) / scale (τ ^ 3) N s) * (1 - penalty s * (j * p)) ≤ M :=
      (mul_le_of_le_one_right hpos'.le hw).trans hgM
    have hP : potential g (scale (τ ^ 3) N) (fun i => Real.exp (lam * gain (τ ^ 3) N i)) s j p ≤
        Real.exp (lam * (3 / 4 * cbrt (4 * (3 * n + 1)))) * M :=
      (mul_le_mul_of_nonneg_left hgw (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hE hM.le)
    calc _ ≤ (3 / 2) ^ (j + p) * (Real.exp (lam * (3 / 4 * cbrt (4 * (3 * n + 1)))) * M) * D := by
          gcongr
      _ ≤ (3 / 2) ^ V * (Real.exp (lam * (3 / 4 * cbrt (4 * (3 * n + 1)))) * M) * D := by
          gcongr
          norm_num
      _ = Real.exp (lam * (3 / 4 * cbrt (4 * (3 * n + 1)))) *
          Real.exp (-(lam * (3 / 4 * cbrt (4 * (3 * n + 1))))) := by
          rw [hD]
          field_simp
      _ ≤ 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end Stretched.Lower

namespace Stretched

open Lower StretchLower

/-- **The lower bound from a subsolution.** If `g` is a strict subsolution for the rate `lam`,
then for every `ε > 0` the stage sum `stageCount 0 1 n` is at least a constant times
`27 ^ n * n! * exp (-(lam + ε) * airyScale * n ^ (1/3))`, for every `n`. -/
theorem lower_of_sub {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ} (h : Sub lam g) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * 27^n * n.factorial *
      Real.exp (-(lam + ε) * airyScale * (n:ℝ)^((1:ℝ)/3)) ≤ (PetalUpper.stageCount 0 1 n : ℝ) := by
  obtain ⟨c, n₀, hc, hlarge⟩ := lower_of_sub_large hlam h hε
  refine ⟨min c (Real.exp (-20 * cbrt n₀)), lt_min hc (Real.exp_pos _), fun n => ?_⟩
  rw [show -(lam + ε) * airyScale * (n:ℝ)^((1:ℝ)/3) = -((lam + ε) * airyScale * cbrt n) by
    rw [cbrt]; ring]
  rcases le_total n₀ n with hn | hn
  · refine le_trans ?_ (hlarge n hn)
    gcongr
    exact min_le_left _ _
  · refine le_trans ?_ (stageCount_lower_explicit n)
    have hK := airyScale_pos
    have h1 := cbrt_nonneg (Nat.cast_nonneg (α := ℝ) n)
    have h2 : cbrt n ≤ cbrt n₀ := cbrt_mono (Nat.cast_nonneg n) (by exact_mod_cast hn)
    have h3 : Real.exp (-((lam + ε) * airyScale * cbrt n)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc _ ≤ Real.exp (-20 * cbrt n₀) * 27 ^ n * n.factorial * 1 := by
          gcongr
          exact min_le_right _ _
      _ = 27 ^ n * n.factorial * Real.exp (-20 * cbrt n₀) := by ring
      _ ≤ 27 ^ n * n.factorial * Real.exp (-20 * cbrt n) := by
          gcongr 27 ^ n * n.factorial * Real.exp ?_
          linarith

end Stretched
