import WritheWords

/-!
# The averaged walk and its loss of energy

Each letter permutes the six states and multiplies by a unimodular weight, so half the sum of
the two letters is a contraction. Six steps lose a definite proportion of the energy, unless
the parameters are close to one of the four resonance points.
-/

namespace Writhe

open Letter

/-- `e^{ir}`. -/
noncomputable def cis (r : ℝ) : ℂ := Complex.exp (r * Complex.I)

theorem norm_cis (r : ℝ) : ‖cis r‖ = 1 := Complex.norm_exp_ofReal_mul_I r

theorem cis_add (r t : ℝ) : cis (r + t) = cis r * cis t := by
  rw [cis, cis, cis, ← Complex.exp_add]; push_cast; ring_nf

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_neg_mul (r : ℝ) : cis (-r) * cis r = 1 := by rw [← cis_add]; simp [cis_zero]

/-- The parameters `(μ, β, γ)` of the characteristic function. -/
structure Param where
  /-- The parameter of `M`. -/
  μ : ℝ
  /-- The parameter of `ξ`. -/
  β : ℝ
  /-- The parameter of `λ`. -/
  γ : ℝ

/-- The exponent contributed by one letter. -/
noncomputable def Param.phase (p : Param) (l : Letter) (x : St) : ℝ :=
  p.μ * dM l x - p.β * ((dM l x + dD l : ℤ) : ℝ) / 2 + p.γ * dT l x / 2

/-- The exponent contributed by a word. -/
noncomputable def Param.sum (p : Param) : Word → St → ℝ
  | [], _ => 0
  | l :: w, x => p.phase l x + p.sum w (next l x)

theorem Param.sum_eq (p : Param) (w : Word) (x : St) :
    p.sum w x = p.μ * total dM w x - p.β * ((total dM w x + imbalance w : ℤ) : ℝ) / 2
      + p.γ * total dT w x / 2 := by
  rw [← total_count w x]
  induction w generalizing x with
  | nil => simp [Param.sum, total]
  | cons l w ih => rw [Param.sum, ih, Param.phase]; simp only [total]; push_cast; ring

/-- The weighted permutation of one letter. -/
noncomputable def act (p : Param) (l : Letter) (f : St → ℂ) : St → ℂ :=
  fun x => cis (p.phase l x) * f (next l x)

/-- Half the sum of the two letters. -/
noncomputable def avg (p : Param) (f : St → ℂ) : St → ℂ :=
  fun x => (act p R f x + act p L f x) / 2

/-- The weighted permutation of a word. -/
noncomputable def actWord (p : Param) : Word → (St → ℂ) → St → ℂ
  | [], f => f
  | l :: w, f => act p l (actWord p w f)

theorem actWord_eq (p : Param) (w : Word) (f : St → ℂ) (x : St) :
    actWord p w f x = cis (p.sum w x) * f (final w x) := by
  induction w generalizing x with
  | nil => simp [actWord, Param.sum, cis_zero, final]
  | cons l w ih => rw [actWord, act, ih, Param.sum, cis_add, final, mul_assoc]

theorem sum_actWord (p : Param) (n : ℕ) (f : St → ℂ) (x : St) :
    ∑ w ∈ words n, actWord p w f x = 2 ^ n * (avg p)^[n] f x := by
  induction n generalizing x with
  | zero => simp [words, actWord]
  | succ n ih =>
    rw [sum_words, Finset.sum_add_distrib, Function.iterate_succ_apply']
    simp only [actWord, act, ← Finset.mul_sum, ih, avg]
    ring

/-! ### Energy -/

/-- The energy of a function on the six states. -/
noncomputable def energy (f : St → ℂ) : ℝ := ∑ x, ‖f x‖ ^ 2

theorem energy_nonneg (f : St → ℂ) : 0 ≤ energy f := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_energy (f : St → ℂ) (x : St) : ‖f x‖ ^ 2 ≤ energy f :=
  Finset.single_le_sum (f := fun x => ‖f x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)

theorem norm_act (p : Param) (l : Letter) (f : St → ℂ) (x : St) :
    ‖act p l f x‖ = ‖f (next l x)‖ := by rw [act, norm_mul, norm_cis, one_mul]

theorem energy_act (p : Param) (l : Letter) (f : St → ℂ) : energy (act p l f) = energy f := by
  have h : Function.Involutive (next l) := next_next l
  simp only [energy, norm_act]
  exact Equiv.sum_comp h.toPerm fun x => ‖f x‖ ^ 2

theorem norm_half_sq (a b : ℂ) :
    ‖(a + b) / 2‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 - ‖a - b‖ ^ 2 / 4 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem energy_avg (p : Param) (f : St → ℂ) :
    energy (avg p f) = energy f - (∑ x, ‖act p R f x - act p L f x‖ ^ 2) / 4 := by
  have h1 := energy_act p R f
  have h2 := energy_act p L f
  have h3 : energy (avg p f) = (energy (act p R f) + energy (act p L f)) / 2
      - (∑ x, ‖act p R f x - act p L f x‖ ^ 2) / 4 := by
    simp only [energy, avg, norm_half_sq]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [h3, h1, h2]; ring

theorem energy_avg_le (p : Param) (f : St → ℂ) : energy (avg p f) ≤ energy f := by
  rw [energy_avg]
  have : 0 ≤ ∑ x, ‖act p R f x - act p L f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem energy_iterate_le (p : Param) (f : St → ℂ) {m n : ℕ} (h : m ≤ n) :
    energy ((avg p)^[n] f) ≤ energy ((avg p)^[m] f) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [Function.iterate_succ_apply']; exact (energy_avg_le p _).trans ih

/-- The square root of the energy lost in six steps. -/
noncomputable def loss (p : Param) (f : St → ℂ) : ℝ := √(energy f - energy ((avg p)^[6] f))

theorem loss_nonneg (p : Param) (f : St → ℂ) : 0 ≤ loss p f := Real.sqrt_nonneg _

theorem loss_sq (p : Param) (f : St → ℂ) :
    loss p f ^ 2 = energy f - energy ((avg p)^[6] f) :=
  Real.sq_sqrt (sub_nonneg.2 (energy_iterate_le p f (Nat.zero_le 6)))

/-- Along six steps, each letter is close to the average. -/
theorem act_near (p : Param) (f : St → ℂ) (l : Letter) {k : ℕ} (hk : k < 6) (x : St) :
    ‖act p l ((avg p)^[k] f) x - (avg p)^[k + 1] f x‖ ≤ loss p f := by
  set g := (avg p)^[k] f with hg
  have h1 : energy (avg p g) = energy g - (∑ x, ‖act p R g x - act p L g x‖ ^ 2) / 4 :=
    energy_avg p g
  have h2 : energy g ≤ energy f := energy_iterate_le p f (Nat.zero_le k)
  have h3 : energy ((avg p)^[6] f) ≤ energy (avg p g) := by
    rw [hg, ← Function.iterate_succ_apply' (avg p)]
    exact energy_iterate_le p f hk
  have h4 : ‖act p R g x - act p L g x‖ ^ 2 ≤ ∑ x, ‖act p R g x - act p L g x‖ ^ 2 :=
    Finset.single_le_sum (f := fun x => ‖act p R g x - act p L g x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have h5 : ‖act p R g x - act p L g x‖ ≤ 2 * loss p f := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith [loss_nonneg p f]) |>.2
    rw [mul_pow, loss_sq]; linarith
  rw [Function.iterate_succ_apply', ← hg]
  have h6 : ‖act p l g x - avg p g x‖ = ‖act p R g x - act p L g x‖ / 2 := by
    cases l
    · rw [avg, show act p R g x - (act p R g x + act p L g x) / 2
        = (act p R g x - act p L g x) / 2 by ring, norm_div]; simp
    · rw [avg, show act p L g x - (act p R g x + act p L g x) / 2
        = -((act p R g x - act p L g x) / 2) by ring, norm_neg, norm_div]; simp
  rw [h6]; linarith

theorem actWord_near (p : Param) (f : St → ℂ) (w : Word) (hw : w.length ≤ 6) (x : St) :
    ‖actWord p w f x - (avg p)^[w.length] f x‖ ≤ w.length * loss p f := by
  induction w generalizing x with
  | nil => simp [actWord]
  | cons l w ih =>
    rw [List.length_cons] at hw ⊢
    have h1 := ih (by omega) (next l x)
    have h2 := act_near p f l (k := w.length) (by omega) x
    have h3 : ‖actWord p (l :: w) f x - act p l ((avg p)^[w.length] f) x‖
        ≤ w.length * loss p f := by
      rw [actWord, act, act, ← mul_sub, norm_mul, norm_cis, one_mul]; exact h1
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (act p l ((avg p)^[w.length] f) x) _
      _ ≤ _ := add_le_add h3 h2
      _ = _ := by push_cast; ring

theorem words_near (p : Param) (f : St → ℂ) (v w : Word) (hv : v.length ≤ 6)
    (h : v.length = w.length) (x : St) :
    ‖actWord p v f x - actWord p w f x‖ ≤ 12 * loss p f := by
  have h1 := actWord_near p f v hv x
  have h2 := actWord_near p f w (h ▸ hv) x
  rw [← h, norm_sub_rev] at h2
  have h3 : (v.length : ℝ) ≤ 6 := by exact_mod_cast hv
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ ((avg p)^[v.length] f x) _
    _ ≤ _ := add_le_add h1 h2
    _ ≤ _ := by nlinarith [loss_nonneg p f]

/-- Two words of equal length with the same endpoint: either their weights nearly agree, or
the function is small there. -/
theorem weights_near (p : Param) (f : St → ℂ) (v w : Word) (hv : v.length ≤ 6)
    (h : v.length = w.length) (x y : St) (h1 : final v x = y) (h2 : final w x = y) (r : ℝ)
    (hr : p.sum v x - p.sum w x = r) :
    ‖cis r - 1‖ * ‖f y‖ ≤ 12 * loss p f := by
  have h3 := words_near p f v w hv h x
  rw [actWord_eq, actWord_eq, h1, h2, show p.sum v x = r + p.sum w x by linarith, cis_add] at h3
  rwa [show cis r * cis (p.sum w x) * f y - cis (p.sum w x) * f y
    = cis (p.sum w x) * ((cis r - 1) * f y) by ring, norm_mul, norm_cis, one_mul, norm_mul] at h3

/-- The distance from the resonance points. -/
noncomputable def Param.gap (p : Param) : ℝ :=
  ‖cis (2 * p.μ) - 1‖ + ‖cis (p.β + p.γ) - 1‖ + ‖cis (2 * p.γ) - 1‖

theorem Param.gap_nonneg (p : Param) : 0 ≤ p.gap := by unfold gap; positivity

theorem norm_cis_sub_one_le (r : ℝ) : ‖cis r - 1‖ ≤ 2 := by
  calc _ ≤ ‖cis r‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_cis]; norm_num

theorem Param.gap_le (p : Param) : p.gap ≤ 6 := by
  have h1 := norm_cis_sub_one_le (2 * p.μ)
  have h2 := norm_cis_sub_one_le (p.β + p.γ)
  have h3 := norm_cis_sub_one_le (2 * p.γ)
  unfold gap; linarith

theorem cis_sub_one_add (r t : ℝ) : ‖cis (r + t) - 1‖ ≤ ‖cis r - 1‖ + ‖cis t - 1‖ := by
  rw [cis_add, show cis r * cis t - 1 = cis r * (cis t - 1) + (cis r - 1) by ring]
  calc _ ≤ _ := norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_cis, one_mul, add_comm]

theorem cis_sub_one_neg (r : ℝ) : ‖cis (-r) - 1‖ = ‖cis r - 1‖ := by
  rw [show cis (-r) - 1 = -(cis (-r) * (cis r - 1)) by rw [mul_sub, cis_neg_mul]; ring,
    norm_neg, norm_mul, norm_cis, one_mul]

theorem gap_mul_center (p : Param) (f : St → ℂ) (s : Bool) :
    p.gap * ‖f (.c, s)‖ ≤ 120 * loss p f := by
  have hN := norm_nonneg (f (.c, s))
  have a1 := weights_near p f [L, L] [R, R] (by decide) rfl (.c, s) (.c, s)
    (by cases s <;> rfl) (by cases s <;> rfl) (2 * p.β)
    (by cases s <;> simp [Param.sum, Param.phase, next, dM, dT, dD, sgn] <;> ring)
  have a2 := weights_near p f [R, L, R] [L, R, L] (by decide) rfl (.c, !s) (.c, s)
    (by cases s <;> rfl) (by cases s <;> rfl) (2 * p.μ - 2 * p.β)
    (by cases s <;> simp [Param.sum, Param.phase, next, dM, dT, dD, sgn] <;> ring)
  have a3 : ‖cis (2 * p.γ) - 1‖ * ‖f (.c, s)‖ ≤ 12 * loss p f := by
    cases s
    · exact weights_near p f [R, R, R, L, L, R] [R, L, R, R, L, R] (by decide) rfl
        (.c, false) (.c, false) rfl rfl (2 * p.γ)
        (by simp [Param.sum, Param.phase, next, dM, dT, dD, sgn]; ring)
    · exact weights_near p f [R, L, R, R, L, R] [R, R, R, L, L, R] (by decide) rfl
        (.c, true) (.c, true) rfl rfl (2 * p.γ)
        (by simp [Param.sum, Param.phase, next, dM, dT, dD, sgn]; ring)
  have a4 : ∃ r : ℝ, ‖cis r - 1‖ * ‖f (.c, s)‖ ≤ 12 * loss p f ∧
      (r = 2 * p.μ + (p.β + p.γ) + 2 * p.γ ∨ r = 2 * p.μ + (p.β + p.γ) + -(2 * (2 * p.γ))) := by
    refine ⟨_, weights_near p f [R, L, R, R, L, R] [R, R, R, R, R, R] (by decide) rfl
      (.c, s) (.c, s) (by cases s <;> rfl) (by cases s <;> rfl) _ rfl, ?_⟩
    cases s
    · right; simp [Param.sum, Param.phase, next, dM, dT, dD, sgn]; ring
    · left; simp [Param.sum, Param.phase, next, dM, dT, dD, sgn]; ring
  obtain ⟨r, a4, hr⟩ := a4
  have b1 : ‖cis (2 * p.μ) - 1‖ ≤ ‖cis (2 * p.μ - 2 * p.β) - 1‖ + ‖cis (2 * p.β) - 1‖ := by
    have := cis_sub_one_add (2 * p.μ - 2 * p.β) (2 * p.β)
    rwa [sub_add_cancel] at this
  have b2 : ‖cis (p.β + p.γ) - 1‖ ≤ ‖cis r - 1‖ + ‖cis (2 * p.μ) - 1‖
      + 2 * ‖cis (2 * p.γ) - 1‖ := by
    have c1 := cis_sub_one_add (2 * p.γ) (2 * p.γ)
    have c2 := norm_nonneg (cis (2 * p.γ) - 1)
    rcases hr with hr | hr
    · have h1 := cis_sub_one_add r (-(2 * p.μ) + -(2 * p.γ))
      have h2 := cis_sub_one_add (-(2 * p.μ)) (-(2 * p.γ))
      rw [cis_sub_one_neg, cis_sub_one_neg] at h2
      rw [show r + (-(2 * p.μ) + -(2 * p.γ)) = p.β + p.γ by rw [hr]; ring] at h1
      linarith
    · have h1 := cis_sub_one_add r (-(2 * p.μ) + (2 * p.γ + 2 * p.γ))
      have h2 := cis_sub_one_add (-(2 * p.μ)) (2 * p.γ + 2 * p.γ)
      rw [cis_sub_one_neg] at h2
      rw [show r + (-(2 * p.μ) + (2 * p.γ + 2 * p.γ)) = p.β + p.γ by rw [hr]; ring] at h1
      linarith
  have b3 : p.gap ≤ ‖cis r - 1‖ + 2 * ‖cis (2 * p.μ - 2 * p.β) - 1‖ + 2 * ‖cis (2 * p.β) - 1‖
      + 3 * ‖cis (2 * p.γ) - 1‖ := by unfold Param.gap; linarith
  calc _ ≤ _ := mul_le_mul_of_nonneg_right b3 hN
    _ ≤ _ := by nlinarith [loss_nonneg p f]

/-- All values of the function are controlled by those at `c`. -/
theorem gap_mul_le (p : Param) (f : St → ℂ) (x : St) : p.gap * ‖f x‖ ≤ 264 * loss p f := by
  have hl := loss_nonneg p f
  have key : ∀ (s : Bool) (v : Word) (y : St), v.length = 2 → final v (.c, s) = y →
      p.gap * ‖f y‖ ≤ 264 * loss p f := by
    intro s v y hv hy
    have h1 := words_near p f v [R, R] (by omega) hv (.c, s)
    rw [actWord_eq, actWord_eq, hy, show final [R, R] (.c, s) = (.c, s) by cases s <;> rfl] at h1
    have h2 : ‖f y‖ ≤ ‖f (.c, s)‖ + 12 * loss p f := by
      have := norm_sub_norm_le (cis (p.sum v (.c, s)) * f y)
        (cis (p.sum [R, R] (.c, s)) * f (.c, s))
      rw [norm_mul, norm_mul, norm_cis, norm_cis, one_mul, one_mul] at this
      linarith
    have h3 := gap_mul_center p f s
    nlinarith [p.gap_nonneg, p.gap_le]
  obtain ⟨q, s⟩ := x
  cases q
  · exact key (!s) [R, L] _ rfl (by cases s <;> rfl)
  · exact key s [R, R] _ rfl (by cases s <;> rfl)
  · exact key (!s) [L, R] _ rfl (by cases s <;> rfl)

/-- Six steps lose a proportion of the energy that is quadratic in the gap. -/
theorem energy_six (p : Param) (f : St → ℂ) :
    energy ((avg p)^[6] f) ≤ (1 - p.gap ^ 2 / 418176) * energy f := by
  have h1 : p.gap ^ 2 * energy f ≤ 418176 * loss p f ^ 2 := by
    rw [energy, Finset.mul_sum]
    calc _ ≤ ∑ _x : St, 69696 * loss p f ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have := gap_mul_le p f x
          have h0 : 0 ≤ p.gap * ‖f x‖ := mul_nonneg p.gap_nonneg (norm_nonneg _)
          calc p.gap ^ 2 * ‖f x‖ ^ 2 = (p.gap * ‖f x‖) ^ 2 := by ring
            _ ≤ (264 * loss p f) ^ 2 := pow_le_pow_left₀ h0 this 2
            _ = _ := by ring
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, show Fintype.card St = 6 from rfl]
          simp; ring
  rw [loss_sq] at h1
  linarith

end Writhe
