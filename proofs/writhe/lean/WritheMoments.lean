import WritheCorollaries

/-!
# Exact second moments

Proposition 8 and the variances in Theorem 10. The second moments of an additive statistic
satisfy a linear recursion on the six states, which is solved in closed form.
-/

namespace Writhe

open Letter

/-! ### The recursion -/

section Recursion

variable (h : Letter → St → ℤ) (e : St → ℤ)

/-- An additive statistic with a contribution of the final state. -/
def stat (w : Word) (x : St) : ℤ := total h w x + e (final w x)

/-- The sum of `f` of the statistic over the words of length `n` that end at `c`. -/
def moment (k n : ℕ) (x : St) : ℤ := ∑ w ∈ words n, atC (final w x) * stat h e w x ^ k

theorem stat_cons (l : Letter) (w : Word) (x : St) :
    stat h e (l :: w) x = h l x + stat h e w (next l x) := by
  simp only [stat, total, final]; ring

theorem moment_zero (n : ℕ) (x : St) :
    3 * moment h e 0 n x = 2 ^ n + (3 * atC x - 1) * (-1) ^ n := by
  rw [← sum_atC]; simp [moment]

theorem moment_one_succ (n : ℕ) (x : St) : moment h e 1 (n + 1) x =
    (moment h e 1 n (next R x) + h R x * moment h e 0 n (next R x))
      + (moment h e 1 n (next L x) + h L x * moment h e 0 n (next L x)) := by
  simp only [moment, sum_words, stat_cons, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [final]; ring

theorem moment_two_succ (n : ℕ) (x : St) : moment h e 2 (n + 1) x =
    (moment h e 2 n (next R x) + 2 * h R x * moment h e 1 n (next R x)
        + h R x ^ 2 * moment h e 0 n (next R x))
      + (moment h e 2 n (next L x) + 2 * h L x * moment h e 1 n (next L x)
        + h L x ^ 2 * moment h e 0 n (next L x)) := by
  simp only [moment, sum_words, stat_cons, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [final]; ring

/-- The closed form of the number of words. -/
def f₀ (n : ℕ) (x : St) : ℚ := (2 ^ n + (3 * atC x - 1) * (-1) ^ n) / 3

/-- A solution of the recursion gives the moments. -/
theorem solve (f₁ f₂ : ℕ → St → ℚ)
    (h₁ : ∀ x, f₁ 0 x = atC x * e x) (h₂ : ∀ x, f₂ 0 x = atC x * e x ^ 2)
    (s₁ : ∀ n x, f₁ (n + 1) x = (f₁ n (next R x) + h R x * f₀ n (next R x))
      + (f₁ n (next L x) + h L x * f₀ n (next L x)))
    (s₂ : ∀ n x, f₂ (n + 1) x =
      (f₂ n (next R x) + 2 * h R x * f₁ n (next R x) + h R x ^ 2 * f₀ n (next R x))
      + (f₂ n (next L x) + 2 * h L x * f₁ n (next L x) + h L x ^ 2 * f₀ n (next L x)))
    (n : ℕ) (x : St) : (moment h e 1 n x : ℚ) = f₁ n x ∧ (moment h e 2 n x : ℚ) = f₂ n x := by
  have z (n : ℕ) (x : St) : (moment h e 0 n x : ℚ) = f₀ n x := by
    have : (3 : ℚ) * moment h e 0 n x = 2 ^ n + (3 * atC x - 1) * (-1) ^ n := by
      exact_mod_cast moment_zero h e n x
    rw [f₀]; linarith
  induction n generalizing x with
  | zero => rw [h₁, h₂]; simp [moment, words, stat, total, final]
  | succ n ih =>
    rw [moment_one_succ, moment_two_succ, s₁, s₂]
    push_cast
    rw [z, z, (ih _).1, (ih _).2, (ih _).1, (ih _).2]
    exact ⟨rfl, rfl⟩

end Recursion

/-- The words of `W n` are those that lead from `c` to `c`. -/
theorem sum_W (n : ℕ) (s : Bool) (f : Word → ℤ) (g : Word → St → ℤ)
    (h : ∀ w ∈ W n, f w = g w (.c, s)) :
    ∑ w ∈ W n, f w = ∑ w ∈ words n, atC (final w (.c, s)) * g w (.c, s) := by
  rw [W, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases hc : TwoComponents w
  · rw [if_pos hc, atC, if_pos ((twoComponents_iff w s).1 hc), one_mul]
    exact h w (Finset.mem_filter.2 ⟨hw, hc⟩)
  · rw [if_neg hc, atC, if_neg (fun h' => hc ((twoComponents_iff w s).2 h')), zero_mul]

/-! ### Closed forms -/

/-- `7 dM + 3 dD`, the contribution of a letter to `S`. -/
def dS (l : Letter) (x : St) : ℤ := 7 * dM l x + 3 * dD l

/-- `dM + dD`, the contribution of a letter to `-2ξ`. -/
def dX (l : Letter) (x : St) : ℤ := dM l x + dD l

theorem moments_M (n : ℕ) (s : Bool) :
    (moment dM (fun _ => 0) 1 n (.c, s) : ℚ) = 0 ∧
    (moment dM (fun _ => 0) 2 n (.c, s) : ℚ) =
      ((n : ℚ) / 3 - 8 / 9) * 2 ^ n - (-1) ^ n / 9 + 1 :=
  solve dM (fun _ => 0)
    (fun n x => match x with
      | (.b, _) => 2 ^ n / 3 + (-1) ^ n / 6 - 1 / 2
      | (.c, _) => 0
      | (.d, _) => -(2 ^ n / 3 + (-1) ^ n / 6 - 1 / 2))
    (fun n x => match x with
      | (.c, _) => ((n : ℚ) / 3 - 8 / 9) * 2 ^ n - (-1) ^ n / 9 + 1
      | (_, _) => ((n : ℚ) / 3 - 5 / 9) * 2 ^ n + (-1) ^ n / 18 + 1 / 2)
    (by rintro ⟨p, s⟩; cases p <;> cases s <;> simp [atC] <;> norm_num)
    (by rintro ⟨p, s⟩; cases p <;> cases s <;> simp [atC] <;> norm_num)
    (by
      rintro n ⟨p, s⟩
      cases p <;> cases s <;> simp [next, dM, f₀, atC, pow_succ] <;> ring)
    (by
      rintro n ⟨p, s⟩
      cases p <;> cases s <;> simp [next, dM, f₀, atC, pow_succ] <;> ring) n (.c, s)

theorem moments_X (n : ℕ) (s : Bool) :
    (moment dX (fun _ => 0) 1 n (.c, s) : ℚ) = 0 ∧
    (moment dX (fun _ => 0) 2 n (.c, s) : ℚ) =
      (4 * (n : ℚ) / 9 + 8 / 27) * 2 ^ n + (16 * n / 9 - 8 / 27) * (-1) ^ n :=
  solve dX (fun _ => 0)
    (fun n x => match x with
      | (.b, _) => 2 ^ n / 3 - (-1) ^ n / 3
      | (.c, _) => 0
      | (.d, _) => -(2 ^ n / 3 - (-1) ^ n / 3))
    (fun n x => match x with
      | (.c, _) => (4 * (n : ℚ) / 9 + 8 / 27) * 2 ^ n + (16 * n / 9 - 8 / 27) * (-1) ^ n
      | (_, _) => (4 * (n : ℚ) / 9 - 7 / 27) * 2 ^ n + (7 / 27 - 8 * n / 9) * (-1) ^ n)
    (by rintro ⟨p, s⟩; cases p <;> cases s <;> simp [atC])
    (by rintro ⟨p, s⟩; cases p <;> cases s <;> simp [atC])
    (by
      rintro n ⟨p, s⟩
      cases p <;> cases s <;> simp [next, dX, dM, dD, f₀, atC, pow_succ] <;> ring)
    (by
      rintro n ⟨p, s⟩
      cases p <;> cases s <;> simp [next, dX, dM, dD, f₀, atC, pow_succ] <;> ring) n (.c, s)

theorem moments_S (n : ℕ) (s : Bool) :
    (moment dS (fun _ => 0) 1 n (.c, s) : ℚ) = 0 ∧
    (moment dS (fun _ => 0) 2 n (.c, s) : ℚ) =
      ((44 * n - 56) * 2 ^ n + (16 * n + 8) * (-1) ^ n + 48) / 3 :=
  solve dS (fun _ => 0)
    (fun n x => match x with
      | (.b, _) => 7 / 3 * 2 ^ n - (-1) ^ n / 3 - 2
      | (.c, _) => 0
      | (.d, _) => -(7 / 3 * 2 ^ n - (-1) ^ n / 3 - 2))
    (fun n x => match x with
      | (.c, _) => ((44 * n - 56) * 2 ^ n + (16 * n + 8) * (-1) ^ n + 48) / 3
      | (_, _) => (44 * (n : ℚ) / 3 - 21) * 2 ^ n + (1 - 8 * n / 3) * (-1) ^ n + 20)
    (by rintro ⟨p, s⟩; cases p <;> cases s <;> simp [atC] <;> norm_num)
    (by rintro ⟨p, s⟩; cases p <;> cases s <;> simp [atC] <;> norm_num)
    (by
      rintro n ⟨p, s⟩
      cases p <;> cases s <;> simp [next, dS, dM, dD, f₀, atC, pow_succ] <;> ring)
    (by
      rintro n ⟨p, s⟩
      cases p <;> cases s <;> simp [next, dS, dM, dD, f₀, atC, pow_succ] <;> ring) n (.c, s)

theorem moments_T (n : ℕ) (s : Bool) :
    (moment dT (fun x => -sgn x.2) 1 n (.c, s) : ℚ) =
      sgn s * (-2 / 3 * 2 ^ n + 2 / 3 * (-1) ^ n - (-2) ^ n) ∧
    (moment dT (fun x => -sgn x.2) 2 n (.c, s) : ℚ) =
      (8 * (n : ℚ) / 9 + 13 / 27) * 2 ^ n - (94 / 27 + 16 * n / 9) * (-1) ^ n + 4 * (-2) ^ n :=
  solve dT (fun x => -sgn x.2)
    (fun n x => match x with
      | (.c, s) => sgn s * (-2 / 3 * 2 ^ n + 2 / 3 * (-1) ^ n - (-2) ^ n)
      | (_, s) => sgn s * (-1 / 3 * 2 ^ n - 2 / 3 * (-1) ^ n + (-2) ^ n))
    (fun n x => match x with
      | (.c, _) => (8 * (n : ℚ) / 9 + 13 / 27) * 2 ^ n - (94 / 27 + 16 * n / 9) * (-1) ^ n
          + 4 * (-2) ^ n
      | (_, _) => (8 * (n : ℚ) / 9 + 10 / 27) * 2 ^ n + (44 / 27 + 8 * n / 9) * (-1) ^ n
          - 2 * (-2) ^ n)
    (by rintro ⟨p, s⟩; cases p <;> cases s <;> simp [atC, sgn] <;> norm_num)
    (by rintro ⟨p, s⟩; cases p <;> cases s <;> simp [atC, sgn] <;> norm_num)
    (by
      rintro n ⟨p, s⟩
      cases p <;> cases s <;> simp [next, dT, f₀, atC, sgn, pow_succ] <;> ring)
    (by
      rintro n ⟨p, s⟩
      cases p <;> cases s <;> simp [next, dT, f₀, atC, sgn, pow_succ] <;> ring) n (.c, s)

end Writhe
