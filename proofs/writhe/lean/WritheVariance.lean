import WritheMoments

/-!
# Variances

Proposition 8 and the variance of `S` in Theorem 10, for uniform words.
-/

namespace Writhe

open Letter

/-! ### Uniform words -/

/-- The mean of a statistic for a uniform word in `W n` and a uniform relative orientation. -/
noncomputable def wordMean (n : ℕ) (f : Word → Bool → ℝ) : ℝ :=
  (∑ w ∈ W n, ∑ s, f w s) / (2 * (W n).card)

/-- The variance of a statistic for a uniform word and orientation. -/
noncomputable def wordVar (n : ℕ) (f : Word → Bool → ℝ) : ℝ :=
  wordMean n fun w s => (f w s - wordMean n f) ^ 2

theorem wordVar_centred (n : ℕ) (f : Word → Bool → ℝ) (h : ∀ s, ∑ w ∈ W n, f w s = 0) :
    wordVar n f = (∑ s, ∑ w ∈ W n, f w s ^ 2) / (2 * (W n).card) := by
  have h0 : wordMean n f = 0 := by
    rw [wordMean, Finset.sum_comm, Finset.sum_eq_zero fun s _ => h s, zero_div]
  rw [wordVar, h0, wordMean, Finset.sum_comm]
  simp only [sub_zero]

theorem sum_stat (n : ℕ) (s : Bool) (k : ℕ) (h : Letter → St → ℤ) (e : St → ℤ) (f : Word → ℤ)
    (hf : ∀ w ∈ W n, f w = stat h e w (.c, s)) :
    ∑ w ∈ W n, f w ^ k = moment h e k n (.c, s) :=
  sum_W n s _ (fun w x => stat h e w x ^ k) fun w hw => by rw [hf w hw]

theorem selfSum_stat (n : ℕ) (s : Bool) :
    ∀ w ∈ W n, selfSum w s = stat dM (fun _ => 0) w (.c, s) := by
  intro w hw
  rw [selfSum_eq w s (mem_W.1 hw).2, stat, add_zero]

theorem total_add (f g : Letter → St → ℤ) (a b : ℤ) (w : Word) (x : St) :
    total (fun l x => a * f l x + b * g l x) w x = a * total f w x + b * total g w x := by
  induction w generalizing x with
  | nil => simp [total]
  | cons l w ih => simp only [total, ih]; ring

theorem average_stat (n : ℕ) (s : Bool) :
    ∀ w ∈ W n, -(2 * average w) = stat dX (fun _ => 0) w (.c, s) := by
  intro w hw
  have h := (mem_W.1 hw).2
  have h1 := total_add dM (fun l _ => dD l) 1 1 w (.c, s)
  simp only [one_mul] at h1
  rw [two_mul_average w s h, stat, add_zero]
  change _ = total (fun l x => dM l x + dD l) w (.c, s)
  rw [h1, selfSum_eq w s h, total_count]; ring

theorem score_stat (n : ℕ) (s : Bool) : ∀ w ∈ W n, score w s = stat dS (fun _ => 0) w (.c, s) := by
  intro w hw
  have h := (mem_W.1 hw).2
  rw [score, stat, add_zero]
  change _ = total (fun l x => 7 * dM l x + 3 * dD l) w (.c, s)
  rw [total_add dM (fun l _ => dD l) 7 3, selfSum_eq w s h, total_count]

theorem linking_stat (n : ℕ) (s : Bool) :
    ∀ w ∈ W n, 2 * linking w s + sgn s = stat dT (fun x => -sgn x.2) w (.c, s) := by
  intro w hw
  have h := (mem_W.1 hw).2
  rw [two_mul_linking w s h, mixedSum_eq w s h, stat]; ring

/-- The number `2^n + 2 (-1)^n = 3 |W_n|`. -/
theorem denominator {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ n / 2 ≤ 2 ^ n + 2 * (-1) ^ n ∧ (0 : ℝ) < 2 ^ n + 2 * (-1) ^ n := by
  have h1 := card_W_real n
  have h2 := card_W_lower hn
  have h3 := card_W_pos hn
  constructor <;> linarith

theorem score_sum (n : ℕ) (s : Bool) : ∑ w ∈ W n, (score w s : ℝ) = 0 := by
  have h1 := sum_stat n s 1 dS _ (fun w => score w s) (score_stat n s)
  have h2 := (moments_S n s).1
  rw [← h1] at h2
  simp only [pow_one] at h2
  exact_mod_cast h2

/-- The exact variance of `S` for uniform words, formula (8). -/
theorem score_variance (n : ℕ) (hn : 2 ≤ n) :
    wordVar n (fun w s => score w s)
      = 44 * n - 56 + (48 + (120 - 72 * n) * (-1) ^ n) / (2 ^ n + 2 * (-1) ^ n) := by
  have a1 := score_sum n
  have a2 (s : Bool) : ∑ w ∈ W n, (score w s : ℝ) ^ 2
      = ((44 * n - 56) * 2 ^ n + (16 * n + 8) * (-1) ^ n + 48) / 3 := by
    have h1 := sum_stat n s 2 dS _ (fun w => score w s) (score_stat n s)
    have h2 := (moments_S n s).2
    rw [← h1] at h2
    have h := congrArg (Rat.cast (K := ℝ)) h2
    push_cast at h ⊢
    linear_combination h
  have h3 := card_W_real n
  have h4 := (denominator hn).2
  have h5 : (2 : ℝ) * (W n).card = 2 * (2 ^ n + 2 * (-1) ^ n) / 3 := by linarith
  rw [wordVar_centred n _ a1, Fintype.sum_bool, a2, a2, h5]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 ^ n + 2 * (-1) ^ n := ⟨_, rfl⟩
  have h6 : (2 : ℝ) ^ n = D - 2 * (-1) ^ n := by rw [hD]; ring
  rw [← hD] at h4 ⊢
  rw [h6]
  field_simp
  ring

theorem close_quotient {n : ℕ} (hn : 2 ≤ n) (a r B : ℝ) (hr : |r| ≤ B) :
    |(a * (2 ^ n + 2 * (-1) ^ n) + r) / (2 ^ n + 2 * (-1) ^ n) - a| ≤ 2 * B / 2 ^ n := by
  obtain ⟨h1, h2⟩ := denominator hn
  have h3 : (a * (2 ^ n + 2 * (-1) ^ n) + r) / (2 ^ n + 2 * (-1) ^ n) - a
      = r / (2 ^ n + 2 * (-1) ^ n) := by field_simp; ring
  have h4 : (0 : ℝ) < 2 ^ n := by positivity
  have hB : 0 ≤ B := (abs_nonneg r).trans hr
  rw [h3, abs_div, abs_of_pos h2]
  calc |r| / (2 ^ n + 2 * (-1) ^ n) ≤ B / (2 ^ n / 2) := by gcongr
    _ = _ := by field_simp

theorem abs_neg_one_pow (n : ℕ) : |(-1 : ℝ) ^ n| = 1 := by simp

theorem selfSum_sum (n : ℕ) (s : Bool) : ∑ w ∈ W n, (selfSum w s : ℝ) = 0 := by
  have h1 := sum_stat n s 1 dM _ (fun w => selfSum w s) (selfSum_stat n s)
  have h2 := (moments_M n s).1
  rw [← h1] at h2
  simp only [pow_one] at h2
  exact_mod_cast h2

/-- Proposition 8 for `M`. -/
theorem selfSum_variance (n : ℕ) (hn : 2 ≤ n) :
    |wordVar n (fun w s => selfSum w s) - (n - 8 / 3)| ≤ 40 * n / 2 ^ n := by
  have a1 := selfSum_sum n
  have a2 (s : Bool) : ∑ w ∈ W n, (selfSum w s : ℝ) ^ 2
      = ((n : ℝ) / 3 - 8 / 9) * 2 ^ n - (-1) ^ n / 9 + 1 := by
    have h1 := sum_stat n s 2 dM _ (fun w => selfSum w s) (selfSum_stat n s)
    have h2 := (moments_M n s).2
    rw [← h1] at h2
    have h := congrArg (Rat.cast (K := ℝ)) h2
    push_cast at h ⊢
    linear_combination h
  have h3 := card_W_real n
  have h4 := (denominator hn).2
  have h5 : (2 : ℝ) * (W n).card = 2 * (2 ^ n + 2 * (-1) ^ n) / 3 := by linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h6 := close_quotient hn (n - 8 / 3) (3 + (5 - 2 * n) * (-1) ^ n) (20 * n) (by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h, abs_le] <;> constructor <;> linarith)
  rw [wordVar_centred n _ a1, Fintype.sum_bool, a2, a2, h5]
  refine le_of_eq_of_le ?_ (h6.trans (le_of_eq (by ring)))
  congr 2
  field_simp
  ring

theorem average_sums (n : ℕ) :
    ∑ w ∈ W n, (average w : ℝ) = 0 ∧ ∑ w ∈ W n, (average w : ℝ) ^ 2
      = ((n : ℝ) / 9 + 2 / 27) * 2 ^ n + (4 * n / 9 - 2 / 27) * (-1) ^ n := by
  have h1 := sum_stat n true 1 dX _ (fun w => -(2 * average w)) (average_stat n true)
  have h2 := (moments_X n true).1
  have h3 := sum_stat n true 2 dX _ (fun w => -(2 * average w)) (average_stat n true)
  have h4 := (moments_X n true).2
  rw [← h1] at h2
  rw [← h3] at h4
  have h5 : ∑ w ∈ W n, (-(2 * (average w : ℝ))) ^ 1 = 0 := by exact_mod_cast h2
  have h6 : ∑ w ∈ W n, (-(2 * (average w : ℝ))) ^ 2
      = (4 * (n : ℝ) / 9 + 8 / 27) * 2 ^ n + (16 * n / 9 - 8 / 27) * (-1) ^ n := by
    have h := congrArg (Rat.cast (K := ℝ)) h4
    push_cast at h ⊢
    linear_combination h
  constructor
  · have : ∑ w ∈ W n, (-(2 * (average w : ℝ))) ^ 1 = -2 * ∑ w ∈ W n, (average w : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  · have : ∑ w ∈ W n, (-(2 * (average w : ℝ))) ^ 2 = 4 * ∑ w ∈ W n, (average w : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith

/-- Proposition 8 for `ξ`. -/
theorem average_variance (n : ℕ) (hn : 2 ≤ n) :
    |wordVar n (fun w _ => average w) - (n / 3 + 2 / 9)| ≤ 40 * n / 2 ^ n := by
  obtain ⟨a1, a2⟩ := average_sums n
  have h3 := card_W_real n
  have h4 := (denominator hn).2
  have h5 : (2 : ℝ) * (W n).card = 2 * (2 ^ n + 2 * (-1) ^ n) / 3 := by linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h6 := close_quotient hn (n / 3 + 2 / 9) ((2 * n / 3 - 2 / 3) * (-1) ^ n) (20 * n) (by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h, abs_le] <;> constructor <;> linarith)
  rw [wordVar_centred n _ fun _ => a1, Fintype.sum_bool, a2, h5]
  refine le_of_eq_of_le ?_ (h6.trans (le_of_eq (by ring)))
  congr 2
  field_simp
  ring

theorem linking_sums (n : ℕ) (s : Bool) :
    ∑ w ∈ W n, (linking w s : ℝ) ^ 2 = (2 * (n : ℝ) / 9 + 29 / 54) * 2 ^ n
      - (28 / 27 + 4 * n / 9) * (-1) ^ n + 3 / 2 * ((-1) ^ n * 2 ^ n) := by
  have h1 := sum_stat n s 1 dT _ (fun w => 2 * linking w s + sgn s) (linking_stat n s)
  have h2 := (moments_T n s).1
  have h3 := sum_stat n s 2 dT _ (fun w => 2 * linking w s + sgn s) (linking_stat n s)
  have h4 := (moments_T n s).2
  rw [← h1] at h2
  rw [← h3] at h4
  have h5 : ∑ w ∈ W n, (2 * (linking w s : ℝ) + sgn s) ^ 1
      = (sgn s : ℝ) * (-2 / 3 * 2 ^ n + 2 / 3 * (-1) ^ n - (-2) ^ n) := by
    have h := congrArg (Rat.cast (K := ℝ)) h2
    push_cast at h ⊢
    linear_combination h
  have h6 : ∑ w ∈ W n, (2 * (linking w s : ℝ) + sgn s) ^ 2
      = (8 * (n : ℝ) / 9 + 13 / 27) * 2 ^ n - (94 / 27 + 16 * n / 9) * (-1) ^ n + 4 * (-2) ^ n := by
    have h := congrArg (Rat.cast (K := ℝ)) h4
    push_cast at h ⊢
    linear_combination h
  have h7 : (sgn s : ℝ) ^ 2 = 1 := by cases s <;> simp [sgn]
  have h8 := card_W_real n
  have h9 : ∑ w ∈ W n, (linking w s : ℝ) ^ 2 = (∑ w ∈ W n, (2 * (linking w s : ℝ) + sgn s) ^ 2
      - 2 * sgn s * ∑ w ∈ W n, (2 * (linking w s : ℝ) + sgn s) ^ 1
      + (sgn s : ℝ) ^ 2 * (W n).card) / 4 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast; ring
  have h10 : (-2 : ℝ) ^ n = (-1) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [h9, h5, h6, h7, h10]
  linear_combination (1 / 12) * h8
    - (1 / 2) * (-2 / 3 * 2 ^ n + 2 / 3 * (-1) ^ n - (-1) ^ n * 2 ^ n) * h7

theorem linking_mean (n : ℕ) (f : Word → ℝ) :
    ∑ w ∈ W n, ∑ s, f w * linking w s = 0 := by
  refine Finset.sum_eq_zero fun w hw => ?_
  have h := linking_flip w (mem_W.1 hw).2 true
  rw [Fintype.sum_bool, show linking w false = -linking w true from h]
  push_cast; ring

theorem signature_real {n : ℕ} {w : Word} (hw : w ∈ W n) (s : Bool) :
    (signature w s : ℝ) = average w - linking w s := by
  exact_mod_cast signature_eq w s (mem_W.1 hw).2

/-- Proposition 8. All the statistics have mean zero. -/
theorem means (n : ℕ) : wordMean n (fun w s => selfSum w s) = 0 ∧
    wordMean n (fun w _ => average w) = 0 ∧ wordMean n (fun w s => linking w s) = 0 ∧
    wordMean n (fun w s => signature w s) = 0 := by
  have h1 := linking_mean n fun _ => 1
  simp only [one_mul] at h1
  have h2 : ∑ w ∈ W n, ∑ _s : Bool, (average w : ℝ) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun _ _ => (average_sums n).1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [wordMean]
  · rw [Finset.sum_comm, Finset.sum_eq_zero fun s _ => selfSum_sum n s, zero_div]
  · rw [h2, zero_div]
  · rw [h1, zero_div]
  · rw [Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun s _ => signature_real hw s]
    simp only [Finset.sum_sub_distrib]
    rw [h1, h2, sub_zero, zero_div]

/-- Proposition 8 for `λ`. -/
theorem linking_variance (n : ℕ) (hn : 2 ≤ n) :
    |wordVar n (fun w s => linking w s) - (2 * n / 3 + 29 / 18 + 9 / 2 * (-1) ^ n)|
      ≤ 40 * n / 2 ^ n := by
  have h0 := (means n).2.2.1
  have h1 : wordVar n (fun w s => linking w s)
      = (∑ s, ∑ w ∈ W n, (linking w s : ℝ) ^ 2) / (2 * (W n).card) := by
    rw [wordVar, h0, wordMean, Finset.sum_comm]
    simp only [sub_zero]
  have h3 := card_W_real n
  have h4 := (denominator hn).2
  have h5 : (2 : ℝ) * (W n).card = 2 * (2 ^ n + 2 * (-1) ^ n) / 3 := by linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h7 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h6 := close_quotient hn (2 * n / 3 + 29 / 18 + 9 / 2 * (-1) ^ n)
    (-9 - (19 / 3 + 8 * n / 3) * (-1) ^ n) (20 * n) (by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h, abs_le] <;> constructor <;> linarith)
  rw [h1, Fintype.sum_bool, linking_sums, linking_sums, h5]
  refine le_of_eq_of_le ?_ (h6.trans (le_of_eq (by ring)))
  congr 2
  rw [div_eq_div_iff (by positivity) h4.ne']
  linear_combination (-(6 : ℝ) * (2 ^ n + 2 * (-1) ^ n)) * h7

/-- Proposition 8 for `σ`. -/
theorem signature_variance (n : ℕ) (hn : 2 ≤ n) :
    |wordVar n (fun w s => signature w s) - (n + 11 / 6 + 9 / 2 * (-1) ^ n)|
      ≤ 80 * n / 2 ^ n := by
  have m2 := linking_mean n fun w => average w
  obtain ⟨-, h1, h2, h0⟩ := means n
  have key : wordVar n (fun w s => signature w s)
      = wordVar n (fun w _ => average w) + wordVar n (fun w s => linking w s) := by
    simp only [wordVar]
    rw [h0, h1, h2]
    simp only [sub_zero, wordMean]
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    have : ∑ w ∈ W n, ∑ s, (signature w s : ℝ) ^ 2 = ∑ w ∈ W n, (∑ _s : Bool, (average w : ℝ) ^ 2
        + ∑ s, (linking w s : ℝ) ^ 2) - 2 * ∑ w ∈ W n, ∑ s, (average w : ℝ) * linking w s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [signature_real hw, Fintype.sum_bool]; ring
    rw [this, m2, mul_zero, sub_zero]
  have b1 := average_variance n hn
  have b2 := linking_variance n hn
  rw [key]
  rw [abs_le] at b1 b2 ⊢
  have : 80 * (n : ℝ) / 2 ^ n = 40 * n / 2 ^ n + 40 * n / 2 ^ n := by ring
  constructor <;> linarith

end Writhe
