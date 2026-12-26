/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAiryDefs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# One step of the stage walk against a subsolution

A state of the walk has `j` pairs in the current stage and `p` open slots, and `v = j + p` is the
queue width. A slot is closed with weight `2/3` or receives a pair with weight `1/3`, reduced by a
penalty that is proportional to `j`. The factor `1 - c * j * p` replaces this penalty by its
average over a stage, which is proportional to `v`. The main result `step_of_sub` says: if `g` is a
strict subsolution for the rate `lam`, then `g (v / l) * (1 - c * j * p)` loses at most the factor
`exp (-lam / l ^ 2)` in one step, for every large and slowly varying scale `l`.
-/

namespace Stretched.Lower

open Set

/-! ## Taylor expansion -/

/-- The first and the third order Taylor bounds of a `C³` function on a compact interval, with a
common constant that also bounds the function and its first two derivatives. -/
theorem taylor_bounds {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (a b : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc a b,
      |g x| ≤ M ∧ |deriv g x| ≤ M ∧ |deriv (deriv g) x| ≤ M ∧ ∀ y ∈ Icc a b,
        |g y - g x| ≤ M * |y - x| ∧
        |g y - (g x + deriv g x * (y - x) + deriv (deriv g) x * (y - x) ^ 2 / 2)| ≤
          M * |y - x| ^ 3 := by
  have hbd (i : ℕ) (hi : i ≤ 3) : ∃ C : ℝ, ∀ x ∈ Icc a b, |iteratedDeriv i g x| ≤ C := by
    have hc := hg.continuous_iteratedDeriv i (by exact_mod_cast hi)
    simpa using (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨C₀, h₀⟩ := hbd 0 (by norm_num)
  obtain ⟨C₁, h₁⟩ := hbd 1 (by norm_num)
  obtain ⟨C₂, h₂⟩ := hbd 2 (by norm_num)
  obtain ⟨C₃, h₃⟩ := hbd 3 (by norm_num)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h₀ h₁
  have e₂ : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [e₂] at h₂
  set M := 1 + |C₀| + |C₁| + |C₂| + |C₃|
  have hM₀ : C₀ ≤ M := by linarith [le_abs_self C₀, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have hM₁ : C₁ ≤ M := by linarith [le_abs_self C₁, abs_nonneg C₀, abs_nonneg C₂, abs_nonneg C₃]
  have hM₂ : C₂ ≤ M := by linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg C₀, abs_nonneg C₃]
  have hM₃ : C₃ ≤ M := by linarith [le_abs_self C₃, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₀]
  refine ⟨M, by positivity, fun x hx => ⟨(h₀ x hx).trans hM₀, (h₁ x hx).trans hM₁,
    (h₂ x hx).trans hM₂, fun y hy => ⟨?_, ?_⟩⟩⟩
  · have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (f := g) (C := M)
      (fun z _ => (hg.differentiable (by norm_num)).differentiableAt)
      (fun z hz => (h₁ z hz).trans hM₁) hx hy
    simpa using h
  · rcases eq_or_ne x y with rfl | hxy
    · simp
    have hd : UniqueDiffOn ℝ (uIcc x y) := uniqueDiffOn_uIcc hxy
    obtain ⟨z, hz, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxy
      (by norm_num; exact hg.contDiffOn)
    have hder (i : ℕ) (hi : i ≤ 3) : iteratedDerivWithin i g (uIcc x y) x = iteratedDeriv i g x :=
      iteratedDerivWithin_eq_iteratedDeriv hd (hg.contDiffAt.of_le (by exact_mod_cast hi))
        left_mem_uIcc
    rw [taylor_within_apply] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hder 0 (by norm_num),
      hder 1 (by norm_num), hder 2 (by norm_num), iteratedDeriv_zero, iteratedDeriv_one, e₂] at h
    norm_num [Nat.factorial] at h
    have hzI : z ∈ Icc a b := uIcc_subset_Icc hx hy (uIoo_subset_uIcc_self hz)
    have e : g y - (g x + deriv g x * (y - x) + deriv (deriv g) x * (y - x) ^ 2 / 2) =
        iteratedDeriv 3 g z * (y - x) ^ 3 / 6 := by
      rw [← h]
      ring
    rw [e, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have h5 := mul_le_mul_of_nonneg_right ((h₃ z hzI).trans hM₃) (by positivity : 0 ≤ |y - x| ^ 3)
    have h6 : 0 ≤ |iteratedDeriv 3 g z| * |y - x| ^ 3 := by positivity
    linarith

/-! ## The algebra of one step -/

/-- A product is at most the product of the bounds of its factors. -/
theorem mul_le_bound {a z A Z : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (hz : |z| ≤ Z) : a * z ≤ A * Z :=
  calc a * z ≤ a * |z| := mul_le_mul_of_nonneg_left (le_abs_self z) ha
    _ ≤ A * Z := mul_le_mul hA hz (abs_nonneg z) (ha.trans hA)

theorem exp_neg_le {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 := by
  rw [Real.exp_neg]
  refine (inv_anti₀ (by linarith) (Real.add_one_le_exp y)).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [pow_nonneg hy 3]

/-- The step inequality for the Taylor polynomials, with step length `h = 1 / l`. The numbers `u`,
`d`, `e` are the value and the first two derivatives of the subsolution at `(j + p) * h`, and
`a`, `b` are the errors of its values at the two next states. The coefficient of `u` in the terms
with `c` is `j * p + (j + p + 3) / 3`: this is the average of the penalty over a stage. All other
terms are of order `h ^ 3`, and the slack `κ * h ^ 2` pays for them. -/
theorem step_algebra {lam κ M K B h c j p u d e a b : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K)
    (hh : 0 < h) (hh1 : h ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 3 * h ^ 3) (hj : 0 ≤ j) (hp : 1 ≤ p)
    (hB : (j + p + 3) * h ≤ B) (hu0 : 0 < u) (hu : u ≤ M) (hd : |d| ≤ M) (he : |e| ≤ M)
    (ha : |a| ≤ K * h ^ 3) (hb : |b| ≤ K * h ^ 3) (hcjp : c * (j * p) ≤ 1)
    (hsub : ((j + p) * h - lam) * u + κ ≤ e)
    (hsmall : h * (3 * M + 8 * M * B + 3 * M * B ^ 2 + 3 * K * B ^ 2 + K + 3 * lam * M * B ^ 2 +
      lam ^ 2 * M) ≤ κ) :
    Real.exp (-(lam * h ^ 2)) * (u * (1 - c * (j * p))) ≤
      2 / 3 * ((1 - c * (j * (p - 1))) * (u - h * d + h ^ 2 * e / 2 + a)) +
        1 / 3 * ((1 - c * ((j + 1) * (p + 3))) * (u + 2 * h * d + 2 * h ^ 2 * e + b)) := by
  have hM : 0 < M := hu0.trans_le hu
  have hw0 : 0 < (j + p + 3) * h := by positivity
  have hB0 : 0 < B := hw0.trans_le hB
  have hsq : ((j + p + 3) * h) ^ 2 ≤ B ^ 2 := by gcongr
  have hpj : 0 ≤ j * (p - 1) := mul_nonneg hj (by linarith)
  have hjp : 0 ≤ j * p := mul_nonneg hj (by linarith)
  have hq : 0 ≤ (j + 1) * (p + 3) := by positivity
  -- the terms that contain the penalty and the corrector
  have t1 : c * u * ((j + p + 3) / 3) ≤ h ^ 2 * ((j + p) * h * u) + 3 * M * h ^ 3 := by
    calc c * u * ((j + p + 3) / 3) ≤ 3 * h ^ 3 * u * ((j + p + 3) / 3) := by gcongr
      _ = h ^ 2 * ((j + p) * h * u) + 3 * u * h ^ 3 := by ring
      _ ≤ _ := by gcongr
  have t2 : c * (h * (8 / 3 * j + 2 / 3 * p + 2)) * d ≤ 3 * h ^ 3 * (8 / 3 * B) * M := by
    refine mul_le_bound (by positivity) ?_ hd
    have : h * (8 / 3 * j + 2 / 3 * p + 2) ≤ 8 / 3 * B := by nlinarith
    gcongr
  have t3 : c * (h ^ 2 * (1 / 3 * (j * (p - 1)) + 2 / 3 * ((j + 1) * (p + 3)))) * e ≤
      3 * h ^ 3 * B ^ 2 * M := by
    refine mul_le_bound (by positivity) ?_ he
    have h1 : 1 / 3 * (j * (p - 1)) + 2 / 3 * ((j + 1) * (p + 3)) ≤ (j + p + 3) ^ 2 := by
      nlinarith
    have : h ^ 2 * (1 / 3 * (j * (p - 1)) + 2 / 3 * ((j + 1) * (p + 3))) ≤ B ^ 2 := by
      calc _ ≤ h ^ 2 * (j + p + 3) ^ 2 := by gcongr
        _ = ((j + p + 3) * h) ^ 2 := by ring
        _ ≤ _ := hsq
    gcongr
  have h3 : h ^ 3 ≤ h := by nlinarith [pow_le_one₀ (n := 2) hh.le hh1]
  have hE (k z w : ℝ) (hk0 : 0 ≤ k) (hk : k ≤ (j + p + 3) ^ 2) (hz : |z| ≤ K * h ^ 3)
      (hw : w = c * k * z) : w ≤ 3 * K * B ^ 2 * h ^ 3 := by
    rw [hw]
    calc c * k * z ≤ 3 * h ^ 3 * (j + p + 3) ^ 2 * (K * h ^ 3) :=
          mul_le_bound (by positivity) (by gcongr) hz
      _ = 3 * K * ((j + p + 3) * h) ^ 2 * h ^ 3 * h := by ring
      _ ≤ 3 * K * B ^ 2 * h ^ 3 * 1 := by gcongr
      _ = _ := by ring
  have t4 := hE (j * (p - 1)) a _ hpj (by nlinarith) ha rfl
  have t5 := hE ((j + 1) * (p + 3)) b _ hq (by nlinarith) hb rfl
  -- the left side
  have t6 : lam * h ^ 2 * u * (c * (j * p)) ≤ 3 * lam * M * B ^ 2 * h ^ 3 := by
    calc lam * h ^ 2 * u * (c * (j * p)) ≤
          lam * h ^ 2 * M * (3 * h ^ 3 * (j + p + 3) ^ 2) := by
          gcongr
          nlinarith
      _ = 3 * lam * M * ((j + p + 3) * h) ^ 2 * h ^ 3 := by ring
      _ ≤ _ := by gcongr
  have t7 : Real.exp (-(lam * h ^ 2)) * (u * (1 - c * (j * p))) ≤
      u * (1 - c * (j * p)) - lam * h ^ 2 * u + lam * h ^ 2 * u * (c * (j * p)) +
        lam ^ 2 * M * h ^ 3 := by
    have h1 : 0 ≤ u * (1 - c * (j * p)) := mul_nonneg hu0.le (by linarith)
    have h2 := mul_le_mul_of_nonneg_right (exp_neg_le (y := lam * h ^ 2) (by positivity)) h1
    have h4 : (lam * h ^ 2) ^ 2 * (u * (1 - c * (j * p))) ≤ lam ^ 2 * M * h ^ 3 := by
      calc (lam * h ^ 2) ^ 2 * (u * (1 - c * (j * p))) ≤ (lam * h ^ 2) ^ 2 * (M * 1) := by
            gcongr
            linarith [mul_nonneg hc0 hjp]
        _ = lam ^ 2 * M * h ^ 3 * h := by ring
        _ ≤ lam ^ 2 * M * h ^ 3 * 1 := by gcongr
        _ = _ := mul_one _
    linarith
  -- the slack
  have t8 : h ^ 2 * (((j + p) * h - lam) * u + κ) ≤ h ^ 2 * e := by gcongr
  have t9 := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ h ^ 2)
  have ha' := neg_le_of_abs_le ha
  have hb' := neg_le_of_abs_le hb
  linarith

/-! ## Change of the scale -/

/-- If the scale changes by at most `C / l ^ 2`, then the rescaled positions of the next states
move by `O (l⁻³)` only. -/
theorem scale_shift {C X l l' w : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X) (hl : 1 ≤ l) (hCl : 2 * C ≤ l)
    (hll : |l' - l| ≤ C / l ^ 2) (hw0 : 0 ≤ w) (hw : w ≤ (X + 2) * l) :
    0 < l' ∧ |w / l' - w / l| ≤ 2 * C * (X + 2) * (1 / l) ^ 3 := by
  have hl0 : 0 < l := by linarith
  have h1 : C / l ^ 2 ≤ l / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ zero_le_one hl 2, mul_pos hl0 hl0]
  have h2 : l / 2 ≤ l' := by linarith [neg_le_of_abs_le hll]
  have hl' : 0 < l' := by linarith
  refine ⟨hl', ?_⟩
  have e : w / l' - w / l = -(w / (l' * l) * (l' - l)) := by
    field_simp
    ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  calc w / (l' * l) * |l' - l| ≤ (X + 2) * l / (l / 2 * l) * (C / l ^ 2) := by gcongr
    _ = _ := by
      field_simp

/-- The value of `g` at a next state `(v + i) / l'`, `i = -1` or `i = 2`, is its Taylor polynomial
at `v / l` up to an error of order `l⁻³`. -/
theorem next_value {g : ℝ → ℝ} {M X C S l l' v i : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hT : ∀ x ∈ Icc (-1) (X + 3), ∀ y ∈ Icc (-1) (X + 3), |g y - g x| ≤ M * |y - x| ∧
      |g y - (g x + deriv g x * (y - x) + deriv (deriv g) x * (y - x) ^ 2 / 2)| ≤ M * |y - x| ^ 3)
    (hS : S = 2 * C * (X + 2)) (hl : 2 ≤ l) (hCl : 2 * C ≤ l) (hSl : S ≤ l)
    (hll : |l' - l| ≤ C / l ^ 2) (hv : 1 ≤ v) (hvX : v ≤ X * l) (hi : -1 ≤ i) (hi2 : i ≤ 2) :
    |g ((v + i) / l') - (g (v / l) + deriv g (v / l) * (i * (1 / l)) +
      deriv (deriv g) (v / l) * (i * (1 / l)) ^ 2 / 2)| ≤ (8 * M + M * S) * (1 / l) ^ 3 := by
  have hl0 : 0 < l := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  obtain ⟨hl', hs⟩ := scale_shift (w := v + i) hC hX (by linarith) hCl hll (by linarith)
    (by linarith)
  have hvX' : v / l ≤ X := (div_le_iff₀ hl0).mpr hvX
  have hv0 : 0 ≤ v / l := by positivity
  have hw0 : 0 ≤ (v + i) / l' := div_nonneg (by linarith) hl'.le
  have e1 : (v + i) / l = v / l + i * (1 / l) := by ring
  rw [← hS, e1] at hs
  have hlh : l * (1 / l) = 1 := by field_simp
  have hh0 : 0 < 1 / l := by positivity
  set h := 1 / l
  set x := v / l
  have hh1 : 2 * h ≤ 1 := by nlinarith
  have hih : |i * h| ≤ 2 * h := by
    rw [abs_mul, abs_of_pos hh0]
    gcongr
    exact abs_le.mpr ⟨by linarith, hi2⟩
  have hih' := abs_le.mp hih
  have hSh : S * h ^ 3 ≤ 1 := by
    calc S * h ^ 3 ≤ l * h ^ 3 := by gcongr
      _ = l * h * h ^ 2 := by ring
      _ ≤ 1 := by rw [hlh, one_mul]; exact pow_le_one₀ hh0.le (by linarith)
  have hs' := abs_le.mp (hs.trans hSh)
  have m0 : x ∈ Icc (-1) (X + 3) := ⟨by linarith, by linarith⟩
  have m1 : x + i * h ∈ Icc (-1) (X + 3) := ⟨by linarith, by linarith⟩
  have m2 : (v + i) / l' ∈ Icc (-1) (X + 3) := ⟨by linarith, by linarith⟩
  have h1 := (hT _ m1 _ m2).1
  have h2 := (hT _ m0 _ m1).2
  rw [add_sub_cancel_left] at h2
  have h4 := abs_add_le (g ((v + i) / l') - g (x + i * h))
    (g (x + i * h) - (g x + deriv g x * (i * h) + deriv (deriv g) x * (i * h) ^ 2 / 2))
  rw [sub_add_sub_cancel] at h4
  calc _ ≤ _ := h4
    _ ≤ M * (S * h ^ 3) + M * (2 * h) ^ 3 := by
        refine add_le_add (h1.trans ?_) (h2.trans ?_) <;> gcongr
    _ = _ := by ring

/-- **One step of the walk.** For a strict subsolution `g` and a scale `l` that is large and
changes by at most `C / l ^ 2`, the function `g (v / l) * (1 - c * (j * p))`, `v = j + p`, loses
at most the factor `exp (-lam / l ^ 2)` in one step wherever it is positive. Here `c ≤ 3 / l ^ 3`
is the strength of the penalty. In the second term the corrector of the next state and the penalty
are combined in the factor `1 - c * ((j + 1) * (p + 3))`, which is at least `1 / 2`. -/
theorem step_of_sub {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ} (hg : Sub lam g) {C : ℝ} (hC : 0 ≤ C) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ l l' c j p : ℝ, Λ ≤ l → |l' - l| ≤ C / l ^ 2 → 0 ≤ c → c * l ^ 3 ≤ 3 →
      0 ≤ j → 1 ≤ p → 0 < g ((j + p) / l) →
      c * ((j + 1) * (p + 3)) ≤ 1 / 2 ∧
      Real.exp (-(lam * (1 / l) ^ 2)) * (g ((j + p) / l) * (1 - c * (j * p))) ≤
        2 / 3 * ((1 - c * (j * (p - 1))) * g ((j + p - 1) / l')) +
          1 / 3 * ((1 - c * ((j + 1) * (p + 3))) * g ((j + p + 2) / l')) := by
  obtain ⟨X, hX, hXg, -⟩ := hg.bounded
  obtain ⟨κ, hκ, hineq⟩ := hg.ineq
  obtain ⟨M, hM, hT⟩ := taylor_bounds hg.smooth (-1) (X + 3)
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * C * (X + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 8 * M + M * S := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨B, hBX⟩ : ∃ B, B = X + 3 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hBX]; positivity
  obtain ⟨T, hTdef⟩ : ∃ T, T = 3 * M + 8 * M * B + 3 * M * B ^ 2 + 3 * K * B ^ 2 + K +
    3 * lam * M * B ^ 2 + lam ^ 2 * M := ⟨_, rfl⟩
  have hTκ : 0 ≤ T / κ := by rw [hTdef]; positivity
  have hB2 : 0 ≤ 6 * B ^ 2 := by positivity
  refine ⟨2 + 2 * C + S + 6 * B ^ 2 + T / κ, by linarith, ?_⟩
  intro l l' c j p hl hll hc0 hc hj hp hpos
  have hl2 : 2 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hvX : (j + p) / l < X := not_le.mp fun h => not_lt.mpr (hXg _ h) hpos
  have hvl : j + p ≤ X * l := ((div_lt_iff₀ hl0).mp hvX).le
  have hxh : (j + p) / l = (j + p) * (1 / l) := by ring
  have ha := next_value (i := -1) hM hC hX.le (fun x hx => (hT x hx).2.2.2) hS hl2 (by linarith)
    (by linarith) hll (by linarith) hvl le_rfl (by norm_num)
  have hb := next_value (i := 2) hM hC hX.le (fun x hx => (hT x hx).2.2.2) hS hl2 (by linarith)
    (by linarith) hll (by linarith) hvl (by norm_num) le_rfl
  have hh0 : 0 < 1 / l := by positivity
  have hlh : l * (1 / l) = 1 := by field_simp
  rw [← hK] at ha hb
  rw [hxh] at hvX hpos ha hb ⊢
  set h := 1 / l
  have hbig {A : ℝ} (hA : A ≤ l) : h * A ≤ 1 := by
    calc h * A ≤ h * l := by gcongr
      _ = 1 := by rw [mul_comm, hlh]
  have hh1 : 3 * h ≤ 3 / 2 := by linarith [hbig hl2]
  have hBh : (j + p + 3) * h ≤ B := by linarith
  have hch : c ≤ 3 * h ^ 3 := by
    calc c = c * l ^ 3 * h ^ 3 := by rw [mul_assoc, ← mul_pow, hlh, one_pow, mul_one]
      _ ≤ 3 * h ^ 3 := by gcongr
  have hhalf : c * ((j + 1) * (p + 3)) ≤ 1 / 2 := by
    calc c * ((j + 1) * (p + 3)) ≤ 3 * h ^ 3 * (j + p + 3) ^ 2 :=
          mul_le_mul hch (by nlinarith) (by positivity) (by positivity)
      _ = 3 * h * ((j + p + 3) * h) ^ 2 := by ring
      _ ≤ 3 * h * B ^ 2 := by gcongr
      _ = h * (6 * B ^ 2) / 2 := by ring
      _ ≤ 1 / 2 := by linarith [hbig (A := 6 * B ^ 2) (by linarith)]
  refine ⟨hhalf, ?_⟩
  have hcjp : c * (j * p) ≤ 1 := by
    have h1 : j * p ≤ (j + 1) * (p + 3) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h1 hc0]
  have hsmall : h * T ≤ κ := by
    have := hbig (A := T / κ) (by linarith)
    rwa [mul_div_assoc', div_le_one hκ] at this
  have hx0 : 0 ≤ (j + p) * h := by positivity
  obtain ⟨hg0, hg1, hg2, -⟩ := hT ((j + p) * h) ⟨by linarith, by linarith⟩
  rw [hTdef] at hsmall
  have key := step_algebra hlam hK0 hh0 (by linarith) hc0 hch hj hp hBh hpos
    ((le_abs_self _).trans hg0) hg1 hg2 ha hb hcjp (hineq _ hx0 hpos) hsmall
  refine key.trans_eq ?_
  rw [← sub_eq_add_neg (j + p) 1]
  ring

end Stretched.Lower
