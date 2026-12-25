import WritheWalk

/-!
# The Gaussian limit of the characteristic function

At parameters of size `n^{-1/2}`, an explicit corrector turns the constant function into an
approximate eigenfunction of the averaged walk with eigenvalue `1 - Q / (2n)`.
-/

namespace Writhe

open Letter Filter Topology

/-- The quadratic form `Q` of Section 5. -/
noncomputable def Param.Q (p : Param) : ℝ :=
  p.μ ^ 2 - 2 / 3 * p.μ * p.β + p.β ^ 2 / 3 + 2 / 3 * p.γ ^ 2

theorem Param.Q_eq (p : Param) :
    p.Q = 2 / 3 * p.μ ^ 2 + (p.β - p.μ) ^ 2 / 3 + 2 / 3 * p.γ ^ 2 := by unfold Q; ring

theorem Param.Q_nonneg (p : Param) : 0 ≤ p.Q := by rw [Q_eq]; positivity

/-- Multiplication of the parameters by a real number. -/
noncomputable def Param.scale (p : Param) (t : ℝ) : Param := ⟨t * p.μ, t * p.β, t * p.γ⟩

theorem Param.phase_scale (p : Param) (t : ℝ) (l : Letter) (x : St) :
    (p.scale t).phase l x = t * p.phase l x := by simp only [phase, scale]; ring

/-- The first-order corrector. -/
noncomputable def Param.first (p : Param) : St → ℝ
  | (.b, s) => p.μ - p.β / 2 - p.γ * sgn s / 2
  | (.c, s) => -p.γ * sgn s
  | (.d, s) => p.β / 2 - p.μ - p.γ * sgn s / 2

/-- The centred increment for the letter `R`. It has the opposite sign for `L`. -/
noncomputable def Param.incr (p : Param) : St → ℝ
  | (.b, s) => -p.μ - p.γ * sgn s
  | (.c, _) => p.μ - p.β
  | (.d, s) => -p.μ + p.γ * sgn s

/-- The second-order corrector. -/
noncomputable def Param.second (p : Param) : St → ℝ
  | (.b, s) => (p.β ^ 2 - 2 * p.β * p.μ - p.γ ^ 2 - 6 * p.γ * p.μ * sgn s) / 9
  | (.c, _) => -2 * (p.β ^ 2 - 2 * p.β * p.μ - p.γ ^ 2) / 9
  | (.d, s) => (p.β ^ 2 - 2 * p.β * p.μ - p.γ ^ 2 + 6 * p.γ * p.μ * sgn s) / 9

theorem Param.first_R (p : Param) (x : St) :
    p.phase R x + p.first (next R x) = p.first x + p.incr x := by
  obtain ⟨q, s⟩ := x
  cases q <;> cases s <;> simp [phase, first, incr, next, dM, dT, dD, sgn] <;> ring

theorem Param.first_L (p : Param) (x : St) :
    p.phase L x + p.first (next L x) = p.first x + -p.incr x := by
  obtain ⟨q, s⟩ := x
  cases q <;> cases s <;> simp [phase, first, incr, next, dM, dT, dD, sgn] <;> ring

theorem Param.second_eq (p : Param) (x : St) :
    (p.second (next R x) + p.second (next L x)) / 2 - p.second x
      = p.incr x ^ 2 / 2 - p.Q / 2 := by
  obtain ⟨q, s⟩ := x
  cases q <;> cases s <;> simp [second, incr, next, sgn, Q] <;> ring

/-- The corrected constant function. -/
noncomputable def Param.corrected (p : Param) (t : ℝ) (x : St) : ℂ :=
  cis (t * p.first x) * ((1 + t ^ 2 * p.second x : ℝ) : ℂ)

/-- The approximate eigenvalue. -/
noncomputable def Param.eig (p : Param) (t : ℝ) : ℝ := 1 - t ^ 2 * p.Q / 2

theorem norm_cis_sub_one (r : ℝ) : ‖cis r - 1‖ ≤ |r| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := r)
  rwa [mul_comm, Real.norm_eq_abs] at this

theorem cis_add_cis_neg (r : ℝ) : cis r + cis (-r) = ((2 * Real.cos r : ℝ) : ℂ) := by
  rw [cis, cis]
  push_cast
  rw [Complex.two_cos]

theorem avg_corrected (p : Param) (t : ℝ) (x : St) :
    avg (p.scale t) (p.corrected t) x - (p.eig t : ℂ) * p.corrected t x =
      cis (t * p.first x) * (((Real.cos (t * p.incr x) - (1 - (t * p.incr x) ^ 2 / 2) : ℝ) : ℂ)
        + ((t ^ 2 / 2 : ℝ) : ℂ) * ((cis (t * p.incr x) - 1) * (p.second (next R x) : ℂ)
          + (cis (-(t * p.incr x)) - 1) * (p.second (next L x) : ℂ))
        + ((t ^ 4 * p.Q * p.second x / 2 : ℝ) : ℂ)) := by
  have h1 : cis ((p.scale t).phase R x) * cis (t * p.first (next R x))
      = cis (t * p.first x) * cis (t * p.incr x) := by
    rw [← cis_add, ← cis_add, p.phase_scale, ← mul_add, p.first_R, mul_add]
  have h2 : cis ((p.scale t).phase L x) * cis (t * p.first (next L x))
      = cis (t * p.first x) * cis (-(t * p.incr x)) := by
    rw [← cis_add, ← cis_add, p.phase_scale, ← mul_add, p.first_L]; ring_nf
  have h3 := cis_add_cis_neg (t * p.incr x)
  have h4 : ((p.second (next R x) : ℂ) + p.second (next L x)) / 2 - p.second x
      = (p.incr x : ℂ) ^ 2 / 2 - p.Q / 2 := by exact_mod_cast p.second_eq x
  simp only [avg, act, Param.corrected, Param.eig]
  rw [← mul_assoc, ← mul_assoc, h1, h2]
  push_cast at h3 ⊢
  linear_combination (cis (t * p.first x) / 2) * h3 + (cis (t * p.first x) * t ^ 2) * h4

/-- The error of the approximate eigenfunction is of third order. -/
theorem avg_corrected_le (p : Param) : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ →
    ∀ x, ‖avg (p.scale t) (p.corrected t) x - (p.eig t : ℂ) * p.corrected t x‖ ≤ K * t ^ 3 := by
  set A : ℝ := 1 + ∑ x, |p.incr x| with hA
  set S : ℝ := ∑ x, |p.second x| with hS
  have hA1 : 1 ≤ A := by
    have : 0 ≤ ∑ x, |p.incr x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAx (x : St) : |p.incr x| ≤ A := by
    have := Finset.single_le_sum (f := fun x => |p.incr x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
    linarith
  have hSx (x : St) : |p.second x| ≤ S :=
    Finset.single_le_sum (f := fun x => |p.second x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
  have hQ := p.Q_nonneg
  refine ⟨A ^ 4 + A * S + p.Q * S, 1 / A, by positivity, by positivity, fun t ht ht1 x => ?_⟩
  have htA : t * A ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at ht1
  have ht2 : t ≤ 1 := by nlinarith
  have hy : |t * p.incr x| ≤ t * A := by
    rw [abs_mul, abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left (hAx x) ht
  rw [avg_corrected, norm_mul, norm_cis, one_mul]
  have e1 : ‖((Real.cos (t * p.incr x) - (1 - (t * p.incr x) ^ 2 / 2) : ℝ) : ℂ)‖
      ≤ A ^ 4 * t ^ 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |t * p.incr x| ^ 4 * (5 / 96) := Real.cos_bound (hy.trans htA)
      _ ≤ (t * A) ^ 4 * 1 := by gcongr; norm_num
      _ = A ^ 4 * t ^ 3 * t := by ring
      _ ≤ A ^ 4 * t ^ 3 * 1 := by gcongr
      _ = _ := by ring
  have e2 : ‖((t ^ 2 / 2 : ℝ) : ℂ) * ((cis (t * p.incr x) - 1) * (p.second (next R x) : ℂ)
          + (cis (-(t * p.incr x)) - 1) * (p.second (next L x) : ℂ))‖ ≤ A * S * t ^ 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have f1 : ‖(cis (t * p.incr x) - 1) * (p.second (next R x) : ℂ)‖ ≤ (t * A) * S := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((norm_cis_sub_one _).trans hy) (hSx _) (abs_nonneg _) (by positivity)
    have f2 : ‖(cis (-(t * p.incr x)) - 1) * (p.second (next L x) : ℂ)‖ ≤ (t * A) * S := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, cis_sub_one_neg]
      exact mul_le_mul ((norm_cis_sub_one _).trans hy) (hSx _) (abs_nonneg _) (by positivity)
    calc _ ≤ t ^ 2 / 2 * ((t * A) * S + (t * A) * S) := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add f1 f2)
      _ = _ := by ring
  have e3 : ‖((t ^ 4 * p.Q * p.second x / 2 : ℝ) : ℂ)‖ ≤ p.Q * S * t ^ 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ t ^ 4 * p.Q), abs_two]
    calc _ ≤ t ^ 4 * p.Q * S / 1 := by gcongr; exacts [hSx x, by norm_num]
      _ = p.Q * S * t ^ 3 * t := by ring
      _ ≤ p.Q * S * t ^ 3 * 1 := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := norm_add₃_le
    _ ≤ _ := add_le_add (add_le_add e1 e2) e3
    _ = _ := by ring

/-! ### Iteration -/

theorem avg_sub (p : Param) (f g : St → ℂ) : avg p (f - g) = avg p f - avg p g := by
  ext x; simp only [avg, act, Pi.sub_apply]; ring

theorem avg_smul (p : Param) (a : ℂ) (f : St → ℂ) : avg p (a • f) = a • avg p f := by
  ext x; simp only [avg, act, Pi.smul_apply, smul_eq_mul]; ring

theorem iterate_avg_sub (p : Param) (n : ℕ) (f g : St → ℂ) :
    (avg p)^[n] (f - g) = (avg p)^[n] f - (avg p)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, avg_sub]

theorem iterate_avg_smul (p : Param) (n : ℕ) (a : ℂ) (f : St → ℂ) :
    (avg p)^[n] (a • f) = a • (avg p)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, avg_smul]

theorem avg_norm_le (p : Param) (f : St → ℂ) (m : ℝ) (h : ∀ x, ‖f x‖ ≤ m) (x : St) :
    ‖avg p f x‖ ≤ m := by
  rw [avg, norm_div]
  have h1 := norm_add_le (act p R f x) (act p L f x)
  rw [norm_act, norm_act] at h1
  have h2 := h (next R x)
  have h3 := h (next L x)
  simp only [Complex.norm_ofNat]
  linarith

theorem iterate_norm_le (p : Param) (n : ℕ) (f : St → ℂ) (m : ℝ) (h : ∀ x, ‖f x‖ ≤ m) (x : St) :
    ‖(avg p)^[n] f x‖ ≤ m := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => rw [Function.iterate_succ_apply']; exact avg_norm_le p _ m ih x

theorem iterate_eig (p : Param) (g : St → ℂ) (a : ℝ) (ha : |a| ≤ 1) (δ : ℝ)
    (h : ∀ x, ‖avg p g x - (a : ℂ) * g x‖ ≤ δ) (n : ℕ) (x : St) :
    ‖(avg p)^[n] g x - (a : ℂ) ^ n * g x‖ ≤ n * δ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (h x)
    have h1 := avg_norm_le p ((avg p)^[n] g - (a : ℂ) ^ n • g) (n * δ) (by simpa using ih) x
    rw [avg_sub, avg_smul] at h1
    have h2 : ‖(a : ℂ) ^ n * (avg p g x - a * g x)‖ ≤ 1 * δ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (pow_le_one₀ (abs_nonneg _) ha) (h x) (norm_nonneg _) zero_le_one
    rw [Function.iterate_succ_apply']
    calc _ = ‖(avg p ((avg p)^[n] g) - (a : ℂ) ^ n • avg p g) x
          + (a : ℂ) ^ n * (avg p g x - a * g x)‖ := by
            congr 1; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = _ := by push_cast; ring

theorem continuous_iterate (p : Param) (f : ℝ → St → ℂ) (hf : ∀ x, Continuous fun t => f t x)
    (m : ℕ) (x : St) : Continuous fun t => (avg (p.scale t))^[m] (f t) x := by
  induction m generalizing x with
  | zero => exact hf x
  | succ m ih =>
    simp only [Function.iterate_succ_apply', avg, act, p.phase_scale, cis]
    fun_prop

/-! ### The limit along the walk -/

/-- Without parameters, the walk started from the indicator of `c` equidistributes. -/
theorem iterate_zero (m : ℕ) (x : St) :
    (avg ⟨0, 0, 0⟩)^[m] (fun x => (atC x : ℂ)) x
      = 1 / 3 + (3 * (atC x : ℂ) - 1) / 3 * (-1 / 2) ^ m := by
  have h1 := sum_actWord ⟨0, 0, 0⟩ m (fun x => (atC x : ℂ)) x
  have h2 : ∀ w, actWord ⟨0, 0, 0⟩ w (fun x => (atC x : ℂ)) x = (atC (final w x) : ℂ) := by
    intro w; rw [actWord_eq, Param.sum_eq]; simp [cis_zero]
  simp only [h2] at h1
  have h3 : (3 : ℂ) * ∑ w ∈ words m, (atC (final w x) : ℂ)
      = 2 ^ m + (3 * atC x - 1) * (-1) ^ m := by exact_mod_cast sum_atC m x
  rw [h1] at h3
  have h4 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have h5 : (-1 / 2 : ℂ) ^ m = (-1) ^ m / 2 ^ m := div_pow _ _ _
  rw [h5]
  field_simp
  linear_combination h3

/-- The size of the parameters: `t n` behaves like `n^{-1/2}`. -/
structure Scale (t : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ t n
  zero : Tendsto t atTop (𝓝 0)
  square : Tendsto (fun n : ℕ => (n : ℝ) * t n ^ 2) atTop (𝓝 1)

theorem scale_shift : Scale fun n : ℕ => 1 / √((n : ℝ) + 2) where
  nonneg n := by positivity
  zero := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  square := by
    have h : Tendsto (fun n : ℕ => 1 - 2 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_pow, Real.sq_sqrt this.le]
    field_simp
    ring

/-- After a fixed number `m` of steps the walk is close to a third of the corrected function. -/
theorem eventually_near (p : Param) (τ : ℕ → ℝ) (ht : Scale τ) (f : ℝ → St → ℂ)
    (hf : ∀ x, Continuous fun r => f r x) (h0 : ∀ x, f 0 x = atC x) (m : ℕ) (δ : ℝ)
    (hm : (1 / 2 : ℝ) ^ m < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y, ‖(avg (p.scale (τ n)))^[m] (f (τ n)) y
      - (1 / 3 : ℂ) * p.corrected (τ n) y‖ < δ := by
  rw [eventually_all]
  intro y
  have c1 : Continuous fun r => (avg (p.scale r))^[m] (f r) y
      - (1 / 3 : ℂ) * p.corrected r y := by
    refine (continuous_iterate p f hf m y).sub ?_
    simp only [Param.corrected, cis]
    fun_prop
  have c2 := (c1.norm.tendsto 0).comp ht.zero
  refine c2.eventually_lt_const ?_
  have c3 : p.scale 0 = ⟨0, 0, 0⟩ := by simp [Param.scale]
  have c4 : f 0 = fun x => (atC x : ℂ) := funext h0
  rw [c3, c4, iterate_zero]
  have c5 : p.corrected 0 y = 1 := by simp [Param.corrected, cis_zero]
  rw [c5, show (1 / 3 + (3 * (atC y : ℂ) - 1) / 3 * (-1 / 2) ^ m - 1 / 3 * 1 : ℂ)
    = ((3 * (atC y : ℝ) - 1) / 3 : ℝ) * (-1 / 2) ^ m by push_cast; ring, norm_mul, norm_pow,
    Complex.norm_real]
  have c6 : ‖((3 * (atC y : ℝ) - 1) / 3 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le, atC]
    split_ifs <;> norm_num
  have c7 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [c7]
  calc _ ≤ 1 * (1 / 2 : ℝ) ^ m := by gcongr
    _ < _ := by linarith

/-- The powers of the approximate eigenvalue give the Gaussian factor. -/
theorem tendsto_eig (p : Param) (τ : ℕ → ℝ) (ht : Scale τ) (m : ℕ) (x : St) :
    Tendsto (fun n : ℕ => ((p.eig (τ n) : ℝ) : ℂ) ^ (n - m) * p.corrected (τ n) x)
      atTop (𝓝 (Real.exp (-p.Q / 2) : ℝ)) := by
  have b1 : Tendsto (fun n : ℕ => p.eig (τ n) ^ n) atTop (𝓝 (Real.exp (-p.Q / 2))) := by
    have : Tendsto (fun n : ℕ => (n : ℝ) * (-((τ n) ^ 2 * p.Q / 2))) atTop
        (𝓝 (-p.Q / 2)) := by
      have := ht.square.mul_const (-p.Q / 2)
      rw [one_mul] at this
      exact this.congr fun n => by ring
    simpa only [Param.eig, sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto this
  have b2 : Tendsto (fun n : ℕ => p.eig (τ n) ^ m) atTop (𝓝 1) := by
    have : Continuous fun r => p.eig r ^ m := by unfold Param.eig; fun_prop
    have := (this.tendsto 0).comp ht.zero
    rwa [show p.eig 0 ^ m = 1 by simp [Param.eig]] at this
  have b3 : Tendsto (fun n : ℕ => p.eig (τ n) ^ (n - m)) atTop
      (𝓝 (Real.exp (-p.Q / 2))) := by
    have := b1.div b2 one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop m, b2.eventually_ne one_ne_zero] with n hn h1
    rw [Pi.div_apply, div_eq_iff h1, ← pow_add, Nat.sub_add_cancel hn]
  have b4 : Tendsto (fun n : ℕ => p.corrected (τ n) x) atTop (𝓝 1) := by
    have : Continuous fun r => p.corrected r x := by
      simp only [Param.corrected, cis]; fun_prop
    have := (this.tendsto 0).comp ht.zero
    rwa [show p.corrected 0 x = 1 by simp [Param.corrected, cis_zero]] at this
  have := ((Complex.continuous_ofReal.tendsto _).comp b3).mul b4
  simpa using this

/-- Three small errors, for a limit that is a third of `e`. -/
theorem third_close {ε e : ℝ} {u v w : ℂ} (h1 : ‖u - (1 / 3 : ℂ) * v‖ ≤ ε / 4)
    (h2 : ‖v - w‖ < ε / 4) (h3 : ‖w - (e : ℂ)‖ < ε / 4) : ‖u - ((e / 3 : ℝ) : ℂ)‖ < ε := by
  have e4 : u - ((e / 3 : ℝ) : ℂ)
      = (u - (1 / 3 : ℂ) * v) + (1 / 3 : ℂ) * (v - w) + (1 / 3 : ℂ) * (w - (e : ℂ)) := by
    push_cast; ring
  rw [e4]
  refine (norm_add₃_le).trans_lt ?_
  rw [norm_mul, norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by simp]
  linarith [norm_nonneg (v - w)]

/-- Starting from vectors that converge to the indicator of `c`, the walk with parameters
of size `n^{-1/2}` converges to a third of the Gaussian factor. -/
theorem tendsto_iterate (p : Param) (τ : ℕ → ℝ) (ht : Scale τ) (f : ℝ → St → ℂ)
    (hf : ∀ x, Continuous fun r => f r x) (h0 : ∀ x, f 0 x = atC x) (x : St) :
    Tendsto (fun n : ℕ => (avg (p.scale (τ n)))^[n] (f (τ n)) x) atTop
      (𝓝 (Real.exp (-p.Q / 2) / 3 : ℝ)) := by
  obtain ⟨K, δ, hK, hδ, hKδ⟩ := avg_corrected_le p
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < ε / 4 :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  -- the walk after `m` steps, compared with a third of the corrected function
  have a1 := eventually_near p τ ht f hf h0 m (ε / 4) hm
  -- the corrected function under the remaining steps
  have a2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (K * (τ n) ^ 3) < ε / 4 := by
    have : Tendsto (fun n : ℕ => K * τ n * ((n : ℝ) * τ n ^ 2)) atTop (𝓝 0) := by
      simpa using (ht.zero.const_mul K).mul ht.square
    filter_upwards [this.eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith)] with n hn
    calc _ = K * (τ n) * ((n : ℝ) * (τ n) ^ 2) := by ring
      _ < _ := hn
  have a3 : ∀ᶠ n : ℕ in atTop, |p.eig (τ n)| ≤ 1 := by
    have : Tendsto (fun n : ℕ => (τ n) ^ 2 * p.Q) atTop (𝓝 0) := by
      simpa using (ht.zero.pow 2).mul_const p.Q
    filter_upwards [this.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
    have := p.Q_nonneg
    have h1 : 0 ≤ (τ n) ^ 2 * p.Q := by positivity
    rw [Param.eig, abs_le]
    constructor <;> linarith
  have a4 := tendsto_eig p τ ht m x
  have a5 := (Metric.tendsto_nhds.1 a4) (ε / 4) (by linarith)
  filter_upwards [a1, a2, a3, a5, eventually_ge_atTop m,
    (ht.zero.eventually_le_const hδ)] with n h1 h2 h3 h4 h5 h6
  have ht0 : 0 ≤ τ n := ht.nonneg n
  set t := τ n
  set q := p.scale t
  set g := p.corrected t
  have e1 : (avg q)^[n] (f t) = (avg q)^[n - m] ((avg q)^[m] (f t)) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h5]
  have e2 : ‖(avg q)^[n - m] ((avg q)^[m] (f t) - (1 / 3 : ℂ) • g) x‖ ≤ ε / 4 :=
    iterate_norm_le q (n - m) ((avg q)^[m] (f t) - (1 / 3 : ℂ) • g) (ε / 4)
      (fun y => (h1 y).le) x
  have e3 : ‖(avg q)^[n - m] g x - (p.eig t : ℂ) ^ (n - m) * g x‖ < ε / 4 := by
    refine (iterate_eig q g (p.eig t) h3 _ (hKδ t ht0 h6) (n - m) x).trans_lt
      (lt_of_le_of_lt ?_ h2)
    gcongr
    exact Nat.sub_le n m
  rw [iterate_avg_sub, iterate_avg_smul] at e2
  rw [dist_eq_norm] at h4 ⊢
  rw [e1]
  exact third_close e2 e3 h4

/-! ### The characteristic function -/

/-- The vector for the last crossing. -/
noncomputable def Param.outer (p : Param) (x : St) : ℂ :=
  if x.1 = .c then cis (-(p.γ * sgn x.2) / 2) else 0

/-- The sum of `e^{i(μM + βξ + γλ)}` over the words of `W n` and both orientations. -/
noncomputable def charSum (p : Param) (n : ℕ) : ℂ :=
  ∑ w ∈ W n, ∑ s : Bool, cis (p.μ * selfSum w s + p.β * average w + p.γ * linking w s)

/-- The characteristic function of `(M, ξ, λ)` for a uniform word and orientation. -/
noncomputable def charFun (p : Param) (n : ℕ) : ℂ := charSum p n / (2 * (W n).card : ℕ)

theorem exponent_eq (p : Param) (w : Word) (s : Bool) (h : TwoComponents w) :
    p.μ * selfSum w s + p.β * average w + p.γ * linking w s
      = -(p.γ * sgn s) / 2 + (p.sum w (.c, s) + -(p.γ * sgn (final w (.c, s)).2) / 2) := by
  have h1 : (2 : ℝ) * average w = -(selfSum w s + imbalance w) := by
    exact_mod_cast two_mul_average w s h
  have h2 : (2 : ℝ) * linking w s = mixedSum w s := by exact_mod_cast two_mul_linking w s h
  rw [mixedSum_eq w s h] at h2
  rw [Param.sum_eq, ← selfSum_eq w s h]
  push_cast at h2 ⊢
  linear_combination (p.β / 2) * h1 + (p.γ / 2) * h2

theorem charSum_eq (p : Param) (n : ℕ) :
    charSum p n = 2 ^ n * ∑ s : Bool, cis (-(p.γ * sgn s) / 2) * (avg p)^[n] p.outer (.c, s) := by
  rw [charSum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, ← sum_actWord, W, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [actWord_eq, Param.outer]
  by_cases h : TwoComponents w
  · rw [if_pos h, if_pos ((twoComponents_iff w s).1 h), exponent_eq p w s h, cis_add, cis_add]
  · rw [if_neg h, if_neg (fun h' => h ((twoComponents_iff w s).2 h')), mul_zero, mul_zero]

theorem card_W_real (n : ℕ) : 3 * ((W n).card : ℝ) = 2 ^ n + 2 * (-1) ^ n := by
  exact_mod_cast card_W n

theorem card_W_lower {n : ℕ} (hn : 2 ≤ n) : (2 : ℝ) ^ n ≤ 6 * (W n).card := by
  have h1 := card_W_real n
  have h2 : (4 : ℝ) ≤ 2 ^ n := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] at h1 <;> linarith

theorem card_W_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (W n).card := by
  have := card_W_lower hn
  have : (0 : ℝ) < 2 ^ n := by positivity
  linarith

/-- The Gaussian limit of the characteristic function. -/
theorem tendsto_charFun_scale (p : Param) (t : ℕ → ℝ) (ht : Scale t) :
    Tendsto (fun n : ℕ => charFun (p.scale (t n)) n) atTop
      (𝓝 (Real.exp (-p.Q / 2) : ℝ)) := by
  have h1 (s : Bool) := tendsto_iterate p t ht (fun t => (p.scale t).outer)
    (fun x => by
      simp only [Param.outer, Param.scale, cis]
      split_ifs
      · fun_prop
      · exact continuous_const)
    (fun x => by simp [Param.outer, Param.scale, cis_zero, atC]) (.c, s)
  have h2 (s : Bool) : Tendsto (fun n : ℕ => cis (-((p.scale (t n)).γ * sgn s) / 2)) atTop
      (𝓝 1) := by
    have : Continuous fun t : ℝ => cis (-((p.scale t).γ * sgn s) / 2) := by
      simp only [Param.scale, cis]; fun_prop
    have := (this.tendsto 0).comp ht.zero
    rwa [show cis (-((p.scale 0).γ * sgn s) / 2) = 1 by simp [Param.scale, cis_zero]] at this
  have h3 := tendsto_finsetSum (Finset.univ : Finset Bool) fun s _ => (h2 s).mul (h1 s)
  have h4 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n / (2 * (W n).card)) atTop (𝓝 (3 / 2)) := by
    have e1 : Tendsto (fun n : ℕ => (3 / 2 : ℝ) / (1 + 2 * (-1 / 2) ^ n)) atTop
        (𝓝 ((3 / 2) / (1 + 2 * 0))) := by
      refine tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)) (by simp)
      exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; norm_num)
    rw [mul_zero, add_zero, div_one] at e1
    refine e1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have e2 := card_W_real n
    have e3 := card_W_pos hn
    have e4 : (0 : ℝ) < 2 ^ n := by positivity
    have e5 : (-1 / 2 : ℝ) ^ n = (-1) ^ n / 2 ^ n := div_pow _ _ _
    have e6 : 1 + 2 * (-1 / 2 : ℝ) ^ n = 3 * (W n).card / 2 ^ n := by
      rw [e5, e2]; field_simp
    rw [e6]
    field_simp
  have h5 := ((Complex.continuous_ofReal.tendsto _).comp h4).mul h3
  have h6 : (((3 / 2 : ℝ) : ℂ) * ∑ _s : Bool, 1 * ((Real.exp (-p.Q / 2) / 3 : ℝ) : ℂ))
      = ((Real.exp (-p.Q / 2) : ℝ) : ℂ) := by
    simp; ring
  rw [h6] at h5
  refine h5.congr fun n => ?_
  rw [charFun, charSum_eq]
  simp only [Function.comp_apply]
  push_cast
  ring

/-- The Gaussian limit in terms of the number of crossings `c = n + 2`. -/
theorem tendsto_charFun (p : Param) :
    Tendsto (fun c : ℕ => charFun (p.scale (1 / √c)) (c - 2)) atTop
      (𝓝 (Real.exp (-p.Q / 2) : ℝ)) := by
  refine ((tendsto_charFun_scale p _ scale_shift).comp (tendsto_sub_atTop_nat 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with c hc
  simp only [Function.comp_apply]
  rw [show ((c - 2 : ℕ) : ℝ) + 2 = c by exact_mod_cast Nat.sub_add_cancel hc]

/-- The energy after `n` steps, starting from the vector for the last crossing. -/
theorem energy_outer_le (p : Param) (n : ℕ) :
    energy ((avg p)^[n] p.outer) ≤ 4 * Real.exp (-(n * (p.gap ^ 2 / 418176) / 6)) := by
  set r := p.gap ^ 2 / 418176 with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 1 / 10000 := by
    have : p.gap ^ 2 ≤ 36 := by nlinarith [p.gap_nonneg, p.gap_le]
    rw [hr]; linarith
  have h1 (f : St → ℂ) (k : ℕ) : energy ((avg p)^[6 * k] f) ≤ (1 - r) ^ k * energy f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 6 * (k + 1) = 6 + 6 * k by ring, Function.iterate_add_apply]
      calc _ ≤ _ := energy_six p _
        _ ≤ (1 - r) * ((1 - r) ^ k * energy f) := by
            gcongr; linarith
        _ = _ := by ring
  have h2 : energy p.outer = 2 := by
    rw [energy, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Param.outer]
    rw [show (Finset.univ : Finset Pos) = {.b, .c, .d} from rfl]
    simp [norm_cis]
    norm_num
  calc _ ≤ _ := energy_iterate_le p p.outer (Nat.mul_div_le n 6)
    _ ≤ _ := h1 p.outer (n / 6)
    _ ≤ (Real.exp (-r)) ^ (n / 6) * 2 := by
        rw [h2]
        gcongr
        · linarith
        · have := Real.add_one_le_exp (-r); linarith
    _ = Real.exp (-(((n / 6 : ℕ) : ℝ) * r)) * 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (r + -(n * r / 6)) * 2 := by
        have : (n : ℝ) / 6 ≤ ((n / 6 : ℕ) : ℝ) + 1 := by
          have : n ≤ 6 * (n / 6) + 6 := by omega
          have : (n : ℝ) ≤ 6 * ((n / 6 : ℕ) : ℝ) + 6 := by exact_mod_cast this
          linarith
        gcongr
        nlinarith
    _ = Real.exp r * 2 * Real.exp (-(n * r / 6)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
        gcongr
        have : Real.exp r ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
        have h5 : Real.exp (1 / 2) ≤ 2 := by
          have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
          norm_num at this ⊢; exact this
        linarith

theorem norm_charFun_le_one (p : Param) (n : ℕ) : ‖charFun p n‖ ≤ 1 := by
  rw [charFun, norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [Complex.norm_natCast, charSum]
  calc _ ≤ ∑ _w ∈ W n, (2 : ℝ) := norm_sum_le_of_le _ fun w _ =>
        (norm_sum_le _ _).trans (by simp [norm_cis])
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

/-- The characteristic function decays exponentially, at a rate quadratic in the gap. -/
theorem norm_charFun_le (p : Param) (n : ℕ) :
    ‖charFun p n‖ ≤ 12 * Real.exp (-(n * p.gap ^ 2 / 6000000)) := by
  rcases lt_or_ge n 2 with hn | hn
  · have h1 : (n : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hn
    have h2 : p.gap ^ 2 ≤ 36 := by nlinarith [p.gap_nonneg, p.gap_le]
    have h3 : (n : ℝ) * p.gap ^ 2 ≤ 1 * 36 := by gcongr
    have h4 := Real.add_one_le_exp (-(n * p.gap ^ 2 / 6000000))
    linarith [norm_charFun_le_one p n]
  set r := p.gap ^ 2 / 418176 with hr
  have h3 := energy_outer_le p n
  rw [← hr] at h3
  have h4 (s : Bool) : ‖(avg p)^[n] p.outer (.c, s)‖ ≤ 2 * Real.exp (-(n * r / 12)) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (sq_le_energy _ _).trans (h3.trans (le_of_eq ?_))
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring_nf
  have h5 : ‖charSum p n‖ ≤ 2 ^ n * (4 * Real.exp (-(n * r / 12))) := by
    rw [charSum_eq, norm_mul, norm_pow, Complex.norm_ofNat]
    gcongr
    rw [Fintype.sum_bool]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_cis, norm_cis, one_mul, one_mul]
    linarith [h4 true, h4 false]
  have h6 := card_W_lower hn
  have h7 := card_W_pos hn
  rw [charFun, norm_div, div_le_iff₀ (by simpa using h7)]
  have h8 : Real.exp (-(n * r / 12)) ≤ Real.exp (-(n * p.gap ^ 2 / 6000000)) := by
    apply Real.exp_le_exp.2
    rw [hr]
    have : 0 ≤ (n : ℝ) * p.gap ^ 2 := by positivity
    linarith
  have h9 : ‖((2 * (W n).card : ℕ) : ℂ)‖ = 2 * (W n).card := by
    rw [Complex.norm_natCast]; push_cast; ring
  rw [h9]
  calc _ ≤ _ := h5
    _ ≤ (6 * (W n).card) * (4 * Real.exp (-(n * p.gap ^ 2 / 6000000))) := by gcongr
    _ = _ := by ring

end Writhe
