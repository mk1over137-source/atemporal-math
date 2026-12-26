/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAiryDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One step of the stage walk against a supersolution

A state has `T - 1` pairs, of which `j` are in the current stage, and `p` open slots; `v = j + p`.
After the step the length scale is `l`, with `12 * T = l ^ 3 + 4 * v`. The potential is the
product of `f (v / l)` and the corrector `exp (-(j * p) / (4 * T))`.
-/

namespace Stretched.AiryUpper

open Real Set

/-! ## The coefficients of the corrector -/

/-- The increase of the exponent `j * p / (4 * T)` of the corrector when a pair is inserted. -/
noncomputable def rise (j p T : ℝ) : ℝ := ((j + p + 1) * T - j * p) / (4 * T * (T + 1))

theorem rise_eq {j p T : ℝ} (hT : 0 < T) :
    rise j p T = (j + 1) * (p + 1) / (4 * (T + 1)) - j * p / (4 * T) := by
  unfold rise
  field_simp
  ring

theorem rise_nonneg {j p T : ℝ} (hj : 0 ≤ j) (hp : 0 ≤ p) (hT : j + 1 ≤ T) : 0 ≤ rise j p T := by
  have hT0 : 0 < T := by linarith
  apply div_nonneg _ (by positivity)
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hT), mul_nonneg hj hT0.le]

/-- To first order the increase of the corrector is three times `v / l ^ 3`. -/
theorem rise_bounds {j p T N : ℝ} (hj : 0 ≤ j) (hp : 1 ≤ p) (hN : 0 < N)
    (hT : 12 * T = N + 4 * (j + p)) :
    rise j p T ≤ 6 * ((j + p) / N) ∧
      (j + p) / N - 19 * ((j + p) / N) ^ 2 ≤ rise j p T / 3 := by
  obtain ⟨v, hv⟩ : ∃ v, v = j + p := ⟨_, rfl⟩
  have hjp : j * p ≤ v ^ 2 / 4 := by rw [hv]; nlinarith [sq_nonneg (j - p)]
  have hjp0 : 0 ≤ j * p := by positivity
  have hv1 : 1 ≤ v := by linarith
  have hT0 : 0 < T := by linarith
  have hNT : N ≤ 12 * T := by linarith
  have e : rise j p T = (v + 1) / (4 * (T + 1)) - j * p / (4 * T * (T + 1)) := by
    unfold rise
    rw [← hv]
    field_simp
  rw [← hv, e]
  constructor
  · have h1 : 0 ≤ j * p / (4 * T * (T + 1)) := by positivity
    have h2 : (v + 1) / (4 * (T + 1)) ≤ 6 * (v / N) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hN]
      nlinarith
    linarith
  · have h1 : j * p / (4 * T * (T + 1)) ≤ 9 * (v / N) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : N ^ 2 ≤ 144 * (T * (T + 1)) := by nlinarith
      calc j * p * N ^ 2 ≤ v ^ 2 / 4 * (144 * (T * (T + 1))) := by gcongr
        _ = _ := by ring
    have h2 : 3 * (v / N) - 48 * (v / N) ^ 2 ≤ (v + 1) / (4 * (T + 1)) := by
      have e1 : 4 * (T + 1) = (N + 4 * v + 12) / 3 := by linarith
      have e2 : 3 * (v / N) - 48 * (v / N) ^ 2 = 3 * (v * N - 16 * v ^ 2) / N ^ 2 := by
        field_simp
        ring
      rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 0 ≤ N * (4 * v * (v - 1) * 3) := by
        have : 0 ≤ v - 1 := by linarith
        positivity
      nlinarith [pow_pos hN 2, pow_pos (zero_lt_one.trans_le hv1) 3, sq_nonneg v]
    linarith

/-- The two weights with the corrector sum to at most `1 - v / (320 * T)`, for every state. -/
theorem weight_sum {j p T : ℝ} (hj : 0 ≤ j) (hp : 0 ≤ p) (hT : j + 1 ≤ T) (hv : j + p ≤ 3 * T) :
    2 / 3 * exp (j / (4 * T)) + 1 / 3 * ((1 - (j + 1) / (2 * T)) * exp (-rise j p T)) ≤
      1 - (j + p) / (320 * T) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = j / T := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = p / T := ⟨_, rfl⟩
  have ej : j = u * T := by rw [hu]; field_simp
  have ep : p = w * T := by rw [hw]; field_simp
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hT0]; linarith
  have huw : u + w ≤ 3 := by rw [hu, hw, ← add_div, div_le_iff₀ hT0]; exact hv
  obtain ⟨q, hq⟩ : ∃ q, q = min 1 (u + w - u * w) := ⟨_, rfl⟩
  have hq1 : q ≤ 1 := hq ▸ min_le_left _ _
  have hq2 : q ≤ u + w - u * w := hq ▸ min_le_right _ _
  have huq : u ≤ q := by
    rw [hq]
    exact le_min hu1 (by nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hu1)])
  have hvq : (u + w) / 4 ≤ q := by
    rw [hq]
    refine le_min (by linarith) ?_
    nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hu1), mul_nonneg hu0 (sub_nonneg.mpr hu1)]
  have hrise : q / 4 ≤ rise j p T := by
    have e : rise j p T = ((u + w - u * w) * T + 1) / (4 * (T + 1)) := by
      unfold rise
      rw [ej, ep]
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hq2 hT0.le]
  have h1 : exp (j / (4 * T)) ≤ 1 + u / 4 + u ^ 2 / 28 := by
    have e : j / (4 * T) = u / 4 := by rw [ej]; field_simp
    have h := exp_bound' (x := u / 4) (by positivity) (by linarith) (n := 3) (by norm_num)
    rw [e]
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1), sq_nonneg u]
  have h2 : exp (-rise j p T) ≤ 1 - q / 4 + q ^ 2 / 32 := by
    refine (exp_le_exp.mpr (neg_le_neg hrise)).trans ?_
    have hq0 : 0 ≤ q := hu0.trans huq
    have h := quadratic_le_exp_of_nonneg (x := q / 4) (by positivity)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by nlinarith)]
    refine le_trans ?_ h
    rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
    nlinarith [pow_nonneg hq0 4]
  have h3 : 0 ≤ 1 - q / 4 + q ^ 2 / 32 := (exp_pos _).le.trans h2
  have h4 : (1 - (j + 1) / (2 * T)) * exp (-rise j p T) ≤
      (1 - u / 2) * (1 - q / 4 + q ^ 2 / 32) := by
    have h5 : 1 - (j + 1) / (2 * T) ≤ 1 - u / 2 := by
      have : u / 2 ≤ (j + 1) / (2 * T) := by
        rw [ej, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      linarith
    calc _ ≤ (1 - u / 2) * exp (-rise j p T) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : (j + p) / (320 * T) = (u + w) / 320 := by rw [ej, ep]; field_simp
  rw [h6]
  have hq0 : 0 ≤ q := hu0.trans huq
  have h7 : u ^ 2 ≤ q := by nlinarith
  have h8 : 7 / 64 * q ≤ (1 - u / 2) * (q / 4 - q ^ 2 / 32) := by
    have h9 : 7 / 32 * q ≤ q / 4 - q ^ 2 / 32 := by nlinarith
    calc 7 / 64 * q = 1 / 2 * (7 / 32 * q) := by ring
      _ ≤ _ := by gcongr <;> linarith
  nlinarith

/-! ## Taylor's formula for the two steps -/

/-- Taylor's formula of order three with a bounded third derivative on the half line. -/
theorem taylor_three {f : ℝ → ℝ} {M x y : ℝ} (hf : ContDiff ℝ 3 f)
    (h3 : ∀ x : ℝ, 0 ≤ x → |iteratedDeriv 3 f x| ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f y ≤ f x + deriv f x * (y - x) + deriv (deriv f) x * (y - x) ^ 2 / 2 +
      M * |y - x| ^ 3 / 6 := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne
    (by exact_mod_cast hf.contDiffOn)
  have hu : UniqueDiffOn ℝ (uIcc x y) := uniqueDiffOn_uIcc hne
  have e1 : iteratedDerivWithin 1 f (uIcc x y) x = deriv f x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le (by norm_num)).contDiffAt left_mem_uIcc,
      iteratedDeriv_one]
  have e2 : iteratedDerivWithin 2 f (uIcc x y) x = deriv (deriv f) x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le (by norm_num)).contDiffAt left_mem_uIcc,
      iteratedDeriv_succ, iteratedDeriv_one]
  have hξ0 : 0 ≤ ξ := (le_min hx hy).trans hξ.1.le
  have h4 : iteratedDeriv 3 f ξ * (y - x) ^ 3 ≤ M * |y - x| ^ 3 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]
    gcongr
    exact h3 ξ hξ0
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, zero_add, e1, e2] at h
  norm_num [Nat.factorial] at h
  linarith

/-- In the mean over the steps `-h` and `2 * h` the first order terms cancel. -/
theorem taylor_mean {f : ℝ → ℝ} {M x h : ℝ} (hf : ContDiff ℝ 3 f)
    (h3 : ∀ x : ℝ, 0 ≤ x → |iteratedDeriv 3 f x| ≤ M) (hh : 0 ≤ h) (hx : h ≤ x) :
    2 / 3 * f (x - h) + 1 / 3 * f (x + 2 * h) ≤
      f x + h ^ 2 * deriv (deriv f) x + M * h ^ 3 := by
  have h1 := taylor_three hf h3 (hh.trans hx) (sub_nonneg.mpr hx)
  have h2 := taylor_three hf h3 (hh.trans hx) (show 0 ≤ x + 2 * h by linarith)
  have hM : 0 ≤ M := (abs_nonneg _).trans (h3 0 le_rfl)
  rw [show x - h - x = -h by ring, abs_neg, abs_of_nonneg hh] at h1
  rw [show x + 2 * h - x = 2 * h by ring, abs_of_nonneg (by linarith)] at h2
  have : 0 ≤ M * h ^ 3 := by positivity
  nlinarith

/-- A bound of the derivative on the half line is a Lipschitz constant there. -/
theorem lipschitz_half {f : ℝ → ℝ} {M x y : ℝ} (hf : ContDiff ℝ 3 f)
    (h1 : ∀ x : ℝ, 0 ≤ x → |deriv f x| ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |f y - f x| ≤ M * |y - x| := by
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (f := f) (C := M)
    (fun z _ => (hf.differentiable (by norm_num)).differentiableAt)
    (fun z hz => by simpa using h1 z hz) (x := x) (y := y) hx hy
  simpa using h

/-! ## One step in the bulk and far out -/

/-- The mean of `f` over one step, with the weights of the walk and of the corrector. -/
noncomputable def mean (f : ℝ → ℝ) (l j p T : ℝ) : ℝ :=
  2 / 3 * (exp (j / (4 * T)) * f ((j + p - 1) / l)) +
    1 / 3 * ((1 - (j + 1) / (2 * T)) * exp (-rise j p T) * f ((j + p + 2) / l))

/-- The algebra of the bulk: coefficients near `1` against values near `f₀`. -/
theorem mix_bound {M h z a b f₀ f₁ f₂ E G : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (ha' : a ≤ 3 * z) (hb : 0 ≤ b) (hb' : b ≤ 12 * z)
    (hab : 2 * a / 3 - b / 3 ≤ -z + 19 * z ^ 2)
    (hE : E ≤ 1 + a + a ^ 2) (hG : G ≤ 1 - b + b ^ 2)
    (h₀ : 0 ≤ f₀) (h₀' : f₀ ≤ M) (h₁ : 0 ≤ f₁) (h₁' : f₁ ≤ M) (h₂ : 0 ≤ f₂) (h₂' : f₂ ≤ M)
    (hd₁ : |f₁ - f₀| ≤ M * h) (hd₂ : |f₂ - f₀| ≤ M * (2 * h)) :
    2 / 3 * (E * f₁) + 1 / 3 * (G * f₂) ≤
      2 / 3 * f₁ + 1 / 3 * f₂ - z * f₀ + 10 * M * h * z + 73 * M * z ^ 2 := by
  have e1 : E * f₁ ≤ (1 + a + a ^ 2) * f₁ := by gcongr
  have e2 : G * f₂ ≤ (1 - b + b ^ 2) * f₂ := by gcongr
  have e3 : a * (f₁ - f₀) ≤ 3 * z * (M * h) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd₁) ha).trans (by gcongr)
  have e4 : b * (f₀ - f₂) ≤ 12 * z * (M * (2 * h)) := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hb).trans
      (mul_le_mul_of_nonneg_right hb' (by positivity))
    rwa [abs_sub_comm]
  have e5 : a ^ 2 * f₁ ≤ (3 * z) ^ 2 * M := by gcongr
  have e6 : b ^ 2 * f₂ ≤ (12 * z) ^ 2 * M := by gcongr
  have e7 : (2 * a / 3 - b / 3) * f₀ ≤ (-z + 19 * z ^ 2) * f₀ := by gcongr
  have e8 : 19 * z ^ 2 * f₀ ≤ 19 * z ^ 2 * M := by gcongr
  linarith

/-- One step in the bulk `v ≤ δ * l ^ 3`: the slack `c * (1 + x)` of the supersolution pays for
all errors, and the mean decreases by the factor `1 - lam / l ^ 2`. -/
theorem mean_near {f : ℝ → ℝ} {lam c M δ : ℝ} (hf : ContDiff ℝ 3 f)
    (h0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x ∧ f x ≤ M) (h1 : ∀ x : ℝ, 0 ≤ x → |deriv f x| ≤ M)
    (h3 : ∀ x : ℝ, 0 ≤ x → |iteratedDeriv 3 f x| ≤ M)
    (hs : ∀ x : ℝ, 0 ≤ x → deriv (deriv f) x + c * (1 + x) ≤ (x - lam) * f x)
    (hδ : δ ≤ 1 / 12) (hδM : 73 * M * δ ≤ c / 4)
    {l j p T : ℝ} (hl : 0 < l) (hlM : 10 * M ≤ c / 4 * l) (hj : 0 ≤ j) (hp : 1 ≤ p)
    (hT : 12 * T = l ^ 3 + 4 * (j + p)) (hv : j + p ≤ δ * l ^ 3) :
    mean f l j p T ≤
      (1 - lam / l ^ 2) * f ((j + p) / l) - c / 2 * ((1 + (j + p) / l) / l ^ 2) := by
  have hN : 0 < l ^ 3 := by positivity
  have hT0 : 0 < T := by linarith
  obtain ⟨r1, r2⟩ := rise_bounds hj hp hN hT
  obtain ⟨h, hh⟩ : ∃ h, h = 1 / l := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (j + p) / l := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhx : h ≤ x := by rw [hh, hx]; gcongr; linarith
  have hx0 : 0 ≤ x := hh0.le.trans hhx
  have hz : (j + p) / l ^ 3 = x * h ^ 2 := by rw [hx, hh]; field_simp
  have hzδ : x * h ^ 2 ≤ δ := by rw [← hz, div_le_iff₀ hN]; exact hv
  have hz0 : 0 ≤ x * h ^ 2 := by positivity
  rw [hz] at r1 r2
  have hM : 0 ≤ M := (h0 0 le_rfl).1.trans (h0 0 le_rfl).2
  have ha : j / (4 * T) ≤ 3 * (x * h ^ 2) := by
    rw [← hz, mul_div_assoc', div_le_div_iff₀ (by positivity) hN]
    nlinarith
  have hρ : (j + 1) / (2 * T) ≤ 6 * (x * h ^ 2) := by
    rw [← hz, mul_div_assoc', div_le_div_iff₀ (by positivity) hN]
    nlinarith
  have hT1 : j + 1 ≤ T := by
    have : j + 1 ≤ j + p := by linarith
    nlinarith
  have hr0 := rise_nonneg hj (zero_le_one.trans hp) hT1
  have hρ0 : 0 ≤ (j + 1) / (2 * T) := by positivity
  have hE : exp (j / (4 * T)) ≤ 1 + j / (4 * T) + (j / (4 * T)) ^ 2 := by
    have := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := j / (4 * T))
      (by rw [abs_of_nonneg (by positivity)]; linarith))).2
    linarith
  have hG : (1 - (j + 1) / (2 * T)) * exp (-rise j p T) ≤
      1 - ((j + 1) / (2 * T) + rise j p T) + ((j + 1) / (2 * T) + rise j p T) ^ 2 := by
    have h4 := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := -((j + 1) / (2 * T) + rise j p T))
      (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith))).2
    have h5 : (1 - (j + 1) / (2 * T)) * exp (-rise j p T) ≤
        exp (-((j + 1) / (2 * T) + rise j p T)) := by
      rw [neg_add, exp_add]
      gcongr
      linarith [add_one_le_exp (-((j + 1) / (2 * T)))]
    linarith
  have hab : 2 * (j / (4 * T)) / 3 - ((j + 1) / (2 * T) + rise j p T) / 3 ≤
      -(x * h ^ 2) + 19 * (x * h ^ 2) ^ 2 := by
    have e : 2 * (j / (4 * T)) / 3 - (j + 1) / (2 * T) / 3 = -(1 / (6 * T)) := by
      field_simp
      ring
    have : 0 ≤ 1 / (6 * T) := by positivity
    linarith
  have e1 : (j + p - 1) / l = x - h := by rw [hx, hh]; ring
  have e2 : (j + p + 2) / l = x + 2 * h := by rw [hx, hh]; ring
  have hx1 : 0 ≤ x - h := by linarith
  have hx2 : 0 ≤ x + 2 * h := by linarith
  have d1 := lipschitz_half hf h1 hx0 hx1
  have d2 := lipschitz_half hf h1 hx0 hx2
  rw [show x - h - x = -h by ring, abs_neg, abs_of_pos hh0] at d1
  rw [show x + 2 * h - x = 2 * h by ring, abs_of_pos (show 0 < 2 * h by linarith)] at d2
  have key := mix_bound hM hh0.le (by positivity) ha (by positivity) (by linarith) hab hE hG
    (h0 x hx0).1 (h0 x hx0).2 (h0 _ hx1).1 (h0 _ hx1).2 (h0 _ hx2).1 (h0 _ hx2).2 d1 d2
  have tay := taylor_mean hf h3 hh0.le hhx
  have sup := mul_le_mul_of_nonneg_left (hs x hx0) (sq_nonneg h)
  have q1 : 10 * M * h ≤ c / 4 := by
    rw [hh, mul_one_div, div_le_iff₀ hl]
    exact hlM
  have q2 : 10 * M * h * ((1 + x) * h ^ 2) ≤ c / 4 * ((1 + x) * h ^ 2) := by gcongr
  have q3 : 73 * M * (x * h ^ 2) * (x * h ^ 2) ≤ c / 4 * (x * h ^ 2) := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hδM) hz0
    gcongr
  have q4 : 0 ≤ M * h ^ 3 := by positivity
  have hc : 0 ≤ c := by
    have : 0 ≤ 10 * M * h := by positivity
    linarith
  have q5 : 0 ≤ c / 4 * h ^ 2 := by positivity
  have e3 : lam / l ^ 2 = lam * h ^ 2 := by rw [hh]; field_simp
  have e4 : (1 + x) / l ^ 2 = (1 + x) * h ^ 2 := by rw [hh]; field_simp
  rw [mean, e1, e2, ← hx, e3, e4]
  linarith

/-- One step far out, `δ * l ^ 3 ≤ v`: the values of `f` are close to the constant `η`, and the
corrector alone decreases the mean. -/
theorem mean_far {f : ℝ → ℝ} {η M δ : ℝ} (hη : 0 < η)
    (ht : ∀ x : ℝ, 0 ≤ x → (1 + x) * |f x - η| ≤ M) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 12)
    {l j p T : ℝ} (hl : 1 ≤ l) (hj : 0 ≤ j) (hp : 1 ≤ p) (hT1 : j + 1 ≤ T)
    (hT : 12 * T = l ^ 3 + 4 * (j + p)) (hv : δ * l ^ 3 ≤ j + p) :
    mean f l j p T ≤ (1 - δ / 60) * (η + M / (δ * l ^ 2)) := by
  have hl0 : 0 < l := by linarith
  have hT0 : 0 < T := by linarith
  have hM : 0 ≤ M := by
    have h := ht 0 le_rfl
    have : 0 ≤ (1 + (0 : ℝ)) * |f 0 - η| := by positivity
    linarith
  have hval (y : ℝ) (hy : (j + p - 1) / l ≤ y) : f y ≤ η + M / (δ * l ^ 2) := by
    have h1 : δ * l ^ 2 ≤ 1 + y := by
      have h2 : δ * l ^ 2 ≤ (j + p) / l := by
        rw [le_div_iff₀ hl0]
        linarith
      have h3 : (j + p) / l ≤ 1 + (j + p - 1) / l := by
        have h4 : 1 / l ≤ 1 := (div_le_one hl0).mpr hl
        rw [sub_div]
        linarith
      linarith
    have hy0 : 0 ≤ y := le_trans (div_nonneg (by linarith) hl0.le) hy
    have h4 : |f y - η| ≤ M / (δ * l ^ 2) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (ht y hy0)
    linarith [le_abs_self (f y - η)]
  have h1 := hval _ le_rfl
  have h2 := hval ((j + p + 2) / l) (by gcongr; linarith)
  have hw := weight_sum hj (zero_le_one.trans hp) hT1
    (by have : 0 < l ^ 3 := by positivity
        linarith)
  have hκ : δ / 60 ≤ (j + p) / (320 * T) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h3 : δ * (12 * T) ≤ (j + p) + δ * (4 * (j + p)) := by rw [hT]; linarith
    have h4 : δ * (4 * (j + p)) ≤ 1 / 12 * (4 * (j + p)) := by gcongr
    linarith
  have hρ : 0 ≤ (1 - (j + 1) / (2 * T)) * exp (-rise j p T) := by
    apply mul_nonneg _ (exp_pos _).le
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hB : 0 ≤ η + M / (δ * l ^ 2) := by positivity
  calc mean f l j p T ≤ 2 / 3 * (exp (j / (4 * T)) * (η + M / (δ * l ^ 2))) +
        1 / 3 * ((1 - (j + 1) / (2 * T)) * exp (-rise j p T) * (η + M / (δ * l ^ 2))) := by
        unfold mean
        gcongr
    _ = (2 / 3 * exp (j / (4 * T)) + 1 / 3 * ((1 - (j + 1) / (2 * T)) * exp (-rise j p T))) *
        (η + M / (δ * l ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hB

/-! ## The step with the growth of the length scale -/

/-- Bounds for one step `L → l` of the length scale, `l ^ 3 = L ^ 3 + 4`. -/
theorem scale_step {L l : ℝ} (hL : 2 ≤ L) (hLl : L ≤ l) (h : l ^ 3 = L ^ 3 + 4) :
    3 / 4 * (l - L) ≤ 1 / L ^ 2 ∧ 3 / 4 * (l - L) ≤ 1 / l ^ 2 + 2 / l ^ 3 ∧
      (l - L) / L ≤ 2 / l ^ 3 := by
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have h8 : 8 ≤ L ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ L ^ 3 := by gcongr
  have h1 : (l - L) * (3 * L ^ 2) ≤ 4 := by
    have e : (l - L) * (l ^ 2 + l * L + L ^ 2) = 4 := by linear_combination h
    rw [← e]
    gcongr
    nlinarith
  have a1 : 3 / 4 * (l - L) ≤ 1 / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ⟨a1, a1.trans ?_, ?_⟩
  · have h2 : (l - L) * l ^ 3 ≤ 2 * L ^ 2 := by
      have h3 : l ^ 3 ≤ 3 / 2 * L ^ 3 := by linarith
      have h4 : (l - L) * l ^ 3 ≤ (l - L) * (3 / 2 * L ^ 3) :=
        mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hLl)
      nlinarith [mul_le_mul_of_nonneg_right h1 hL0.le]
    have h5 : l ≤ 3 / 2 * L := by nlinarith [sq_nonneg L]
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h6 : l * (l ^ 2 - L ^ 2) ≤ 2 * L ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ l by linarith), sub_nonneg.mpr hLl]
    nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg l)]
  · rw [div_le_div_iff₀ hL0 (by positivity)]
    have h3 : l ^ 3 ≤ 3 / 2 * L ^ 3 := by linarith
    have h4 : (l - L) * l ^ 3 ≤ (l - L) * (3 / 2 * L ^ 3) :=
      mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hLl)
    nlinarith [mul_le_mul_of_nonneg_right h1 hL0.le]

/-- The bulk step with the gain `exp (3 / 4 * lam * (l - L))` of the exponential factor. -/
theorem near_gain {f : ℝ → ℝ} {lam c M : ℝ} (hlam : 0 < lam) (hf : ContDiff ℝ 3 f)
    (h0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x ∧ f x ≤ M) (h1 : ∀ x : ℝ, 0 ≤ x → |deriv f x| ≤ M)
    (hc : 0 ≤ c) {L l v P : ℝ} (hL : 2 ≤ L) (hLl : L ≤ l) (h : l ^ 3 = L ^ 3 + 4)
    (hl1 : 2 * lam ≤ l) (hl2 : 2 * M + 4 * lam * M ≤ c / 2 * l) (hv : 0 ≤ v)
    (hP : P ≤ (1 - lam / l ^ 2) * f (v / l) - c / 2 * ((1 + v / l) / l ^ 2)) :
    exp (3 / 4 * lam * (l - L)) * P ≤ f (v / L) := by
  obtain ⟨-, a2, a3⟩ := scale_step hL hLl h
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have hx : 0 ≤ v / l := by positivity
  have hM : 0 ≤ M := (h0 0 le_rfl).1.trans (h0 0 le_rfl).2
  obtain ⟨g0, gM⟩ := h0 _ hx
  have hw : 1 ≤ exp (3 / 4 * lam * (l - L)) :=
    one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr hLl))
  have b1 : exp (3 / 4 * lam * (l - L)) * (1 - lam / l ^ 2) ≤ 1 + 4 * lam / l ^ 3 := by
    have e1 : 2 * lam / l ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [mul_nonneg hl0.le (show 0 ≤ l ^ 2 - 1 by nlinarith)]
    have e2 := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := 2 * lam / l ^ 3)
      (by rwa [abs_of_nonneg (by positivity)]))).2
    have e3 : (2 * lam / l ^ 3) ^ 2 ≤ 2 * lam / l ^ 3 := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) e1
    calc _ ≤ exp (3 / 4 * lam * (l - L)) * exp (-(lam / l ^ 2)) := by
          gcongr
          linarith [add_one_le_exp (-(lam / l ^ 2))]
      _ = exp (3 / 4 * lam * (l - L) - lam / l ^ 2) := by rw [← exp_add, ← sub_eq_add_neg]
      _ ≤ exp (2 * lam / l ^ 3) := by
          apply exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left a2 hlam.le
          calc _ = lam * (3 / 4 * (l - L)) - lam / l ^ 2 := by ring
            _ ≤ lam * (1 / l ^ 2 + 2 / l ^ 3) - lam / l ^ 2 := by linarith
            _ = _ := by ring
      _ ≤ 1 + 2 * (2 * lam / l ^ 3) := by linarith
      _ = _ := by ring
  have b2 : f (v / l) ≤ f (v / L) + M * (v / l * (2 / l ^ 3)) := by
    have hd := lipschitz_half hf h1 (show 0 ≤ v / L by positivity) hx
    have e : |v / l - v / L| = v / l * ((l - L) / L) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by gcongr))]
      field_simp
    rw [e] at hd
    have : M * (v / l * ((l - L) / L)) ≤ M * (v / l * (2 / l ^ 3)) := by gcongr
    linarith [le_abs_self (f (v / l) - f (v / L))]
  have b3 : 4 * lam / l ^ 3 * f (v / l) ≤ 4 * lam / l ^ 3 * M := by gcongr
  have b4 : (2 * M + 4 * lam * M) * ((1 + v / l) / l ^ 3) ≤ c / 2 * ((1 + v / l) / l ^ 2) := by
    calc _ ≤ c / 2 * l * ((1 + v / l) / l ^ 3) := by gcongr
      _ = _ := by field_simp
  have b5 : 0 ≤ c / 2 * ((1 + v / l) / l ^ 2) := by positivity
  have b6 : 0 ≤ (M * (1 + 2 * lam * (v / l))) * (2 / l ^ 3) := by positivity
  calc _ ≤ exp (3 / 4 * lam * (l - L)) *
        ((1 - lam / l ^ 2) * f (v / l) - c / 2 * ((1 + v / l) / l ^ 2)) := by gcongr
    _ = exp (3 / 4 * lam * (l - L)) * (1 - lam / l ^ 2) * f (v / l) -
        exp (3 / 4 * lam * (l - L)) * (c / 2 * ((1 + v / l) / l ^ 2)) := by ring
    _ ≤ (1 + 4 * lam / l ^ 3) * f (v / l) - 1 * (c / 2 * ((1 + v / l) / l ^ 2)) := by gcongr
    _ ≤ f (v / L) + M * (v / l * (2 / l ^ 3)) + 4 * lam / l ^ 3 * M -
        (2 * M + 4 * lam * M) * ((1 + v / l) / l ^ 3) := by linarith
    _ = f (v / L) - (M * (1 + 2 * lam * (v / l))) * (2 / l ^ 3) := by ring
    _ ≤ _ := by linarith

/-- The step far out with the gain of the exponential factor. -/
theorem far_gain {f : ℝ → ℝ} {lam η M δ : ℝ} (hlam : 0 < lam)
    (ht : ∀ x : ℝ, 0 ≤ x → (1 + x) * |f x - η| ≤ M) (hM : 0 ≤ M) (hδ0 : 0 < δ) (hδ : δ ≤ 1)
    {L l v P : ℝ} (hL : 2 ≤ L) (hLl : L ≤ l) (h : l ^ 3 = L ^ 3 + 4)
    (hL1 : 2 * lam ≤ δ / 60 * L) (hL2 : 2 * M ≤ (δ / 60) ^ 2 * η * δ * L)
    (hv : δ * l ^ 3 ≤ v) (hP : P ≤ (1 - δ / 60) * (η + M / (δ * l ^ 2))) :
    exp (3 / 4 * lam * (l - L)) * P ≤ f (v / L) := by
  obtain ⟨a1, -, -⟩ := scale_step hL hLl h
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = δ / 60 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = M / (δ * l ^ 2) := ⟨_, rfl⟩
  rw [← hκ] at hL1 hL2 hP
  rw [← he] at hP
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hw0 : 0 ≤ 3 / 4 * lam * (l - L) := mul_nonneg (by positivity) (sub_nonneg.mpr hLl)
  have hw : 3 / 4 * lam * (l - L) ≤ κ / 2 := by
    calc _ = lam * (3 / 4 * (l - L)) := by ring
      _ ≤ lam * (1 / L ^ 2) := by gcongr
      _ ≤ κ / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_left hLL hκ0.le]
  have hexp : exp (3 / 4 * lam * (l - L)) ≤ 1 + κ := by
    have := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := 3 / 4 * lam * (l - L))
      (by rw [abs_of_nonneg hw0]; linarith))).2
    nlinarith
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he2 : 2 * e ≤ κ ^ 2 * η := by
    have hη : 0 ≤ κ ^ 2 * η * δ := by
      by_contra hn
      have : κ ^ 2 * η * δ * L < 0 := mul_neg_of_neg_of_pos (not_le.mp hn) hL0
      linarith
    have h1 : κ ^ 2 * η * δ * L ≤ κ ^ 2 * η * δ * l ^ 2 :=
      mul_le_mul_of_nonneg_left (hLL.trans (by gcongr)) hη
    rw [he, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hx : δ * l ^ 2 ≤ 1 + v / L := by
    have h1 : δ * l ^ 2 ≤ v / l := by
      rw [le_div_iff₀ hl0]
      linarith
    have h2 : v / l ≤ v / L := by gcongr
    linarith
  have hf : η - e ≤ f (v / L) := by
    have h1 : |f (v / L) - η| ≤ e := by
      rw [he, le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (ht _ (by positivity))
    linarith [neg_abs_le (f (v / L) - η)]
  have hη0 : 0 ≤ η := by nlinarith [pow_pos hκ0 2]
  calc _ ≤ exp (3 / 4 * lam * (l - L)) * ((1 - κ) * (η + e)) := by gcongr
    _ ≤ (1 + κ) * ((1 - κ) * (η + e)) :=
        mul_le_mul_of_nonneg_right hexp (mul_nonneg (by linarith) (by positivity))
    _ = η + e - κ ^ 2 * η - κ ^ 2 * e := by ring
    _ ≤ η - e := by nlinarith [mul_nonneg (sq_nonneg κ) he0]
    _ ≤ _ := hf

/-- Uniform constants for a supersolution. -/
theorem super_constants {lam : ℝ} {f : ℝ → ℝ} (h : Super lam f) :
    ∃ m η c M : ℝ, 0 < m ∧ 0 < η ∧ 0 < c ∧ (∀ x : ℝ, 0 ≤ x → m ≤ f x ∧ f x ≤ M) ∧
      (∀ x : ℝ, 0 ≤ x → |deriv f x| ≤ M) ∧ (∀ x : ℝ, 0 ≤ x → |iteratedDeriv 3 f x| ≤ M) ∧
      (∀ x : ℝ, 0 ≤ x → (1 + x) * |f x - η| ≤ M) ∧
      ∀ x : ℝ, 0 ≤ x → deriv (deriv f) x + c * (1 + x) ≤ (x - lam) * f x := by
  obtain ⟨η, hη, ht⟩ := h.tail
  obtain ⟨m, hm, hpos⟩ := h.pos
  obtain ⟨c, hc, hs⟩ := h.ineq
  obtain ⟨C₀, h₀⟩ := ht 1 0 (by norm_num)
  obtain ⟨C₁, h₁⟩ := ht 0 1 (by norm_num)
  obtain ⟨C₃, h₃⟩ := ht 0 3 (by norm_num)
  have e1 (x : ℝ) : iteratedDeriv 1 (fun y => f y - η) x = deriv f x := by
    rw [iteratedDeriv_one, deriv_sub_const]
  have e3 (x : ℝ) : iteratedDeriv 3 (fun y => f y - η) x = iteratedDeriv 3 f x := by
    have : deriv (fun y => f y - η) = deriv f := funext fun y => deriv_sub_const η
    rw [iteratedDeriv_succ', iteratedDeriv_succ' (f := f), this]
  simp only [iteratedDeriv_zero, pow_one] at h₀
  simp only [e1, pow_zero, one_mul] at h₁
  simp only [e3, pow_zero, one_mul] at h₃
  have a₀ := le_abs_self C₀
  have a₁ := le_abs_self C₁
  have a₃ := le_abs_self C₃
  have b₀ := abs_nonneg C₀
  have b₁ := abs_nonneg C₁
  have b₃ := abs_nonneg C₃
  refine ⟨m, η, c, η + |C₀| + |C₁| + |C₃|, hm, hη, hc, fun x hx => ⟨hpos x hx, ?_⟩,
    fun x hx => (h₁ x hx).trans (by linarith), fun x hx => (h₃ x hx).trans (by linarith),
    fun x hx => (h₀ x hx).trans (by linarith), hs⟩
  have h5 := h₀ x hx
  have h6 : |f x - η| ≤ (1 + x) * |f x - η| :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  linarith [le_abs_self (f x - η)]

/-- **One step against a supersolution.** For large length scales the mean of the potential after
the step, with the gain of the exponential factor, is at most the potential before the step. -/
theorem super_step {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ} (h : Super lam f) :
    ∃ K : ℝ, ∀ L l j p T : ℝ, K ≤ L → L ≤ l → l ^ 3 = L ^ 3 + 4 → 0 ≤ j → 1 ≤ p → j + 1 ≤ T →
      12 * T = l ^ 3 + 4 * (j + p) →
      exp (3 / 4 * lam * (l - L)) * mean f l j p T ≤ f ((j + p) / L) := by
  obtain ⟨m, η, c, M, hm, hη, hc, hf, h1, h3, ht, hs⟩ := super_constants h
  have hM : 0 < M := hm.trans_le ((hf 0 le_rfl).1.trans (hf 0 le_rfl).2)
  have h0 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x ∧ f x ≤ M := ⟨hm.le.trans (hf x hx).1, (hf x hx).2⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 12) (c / (292 * M)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 12 := hδ ▸ min_le_left _ _
  have hδ2 : 73 * M * δ ≤ c / 4 := by
    have h4 : δ ≤ c / (292 * M) := hδ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = (40 * M + 4 * M + 8 * lam * M) / c := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = 2 * lam / (δ / 60) := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ K₃, K₃ = 2 * M / ((δ / 60) ^ 2 * η * δ) := ⟨_, rfl⟩
  have k₁ : 0 ≤ K₁ := by rw [hK₁]; positivity
  have k₂ : 0 ≤ K₂ := by rw [hK₂]; positivity
  have k₃ : 0 ≤ K₃ := by rw [hK₃]; positivity
  refine ⟨2 + 2 * lam + K₁ + K₂ + K₃, fun L l j p T hK hLl hl hj hp hT1 hT => ?_⟩
  have g₁ : 40 * M + 4 * M + 8 * lam * M ≤ l * c :=
    (div_le_iff₀ hc).mp (hK₁ ▸ (by linarith : K₁ ≤ l))
  have g₂ : 2 * lam ≤ L * (δ / 60) := (div_le_iff₀ (by positivity)).mp (hK₂ ▸ (by linarith))
  have g₃ : 2 * M ≤ L * ((δ / 60) ^ 2 * η * δ) :=
    (div_le_iff₀ (by positivity)).mp (hK₃ ▸ (by linarith))
  have hlM : 0 ≤ lam * M := by positivity
  rcases le_total (j + p) (δ * l ^ 3) with hv | hv
  · exact near_gain hlam h.smooth h0 h1 hc.le (by linarith) hLl hl (by linarith) (by linarith)
      (by linarith) (mean_near h.smooth h0 h1 h3 hs hδ1 hδ2 (by linarith) (by linarith) hj hp hT hv)
  · exact far_gain hlam ht hM.le hδ0 (by linarith) (by linarith) hLl hl (by linarith)
      (by linarith) hv (mean_far hη ht hδ0 hδ1 (by linarith) hj hp hT1 hT hv)

end Stretched.AiryUpper
