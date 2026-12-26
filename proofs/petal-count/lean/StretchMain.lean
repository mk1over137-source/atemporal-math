/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAltSharp
import StretchLower
import StretchUpperTwo
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The stretched exponential for cancellable petal permutations

`count` has explicit constants and holds for every `n`. `log_bounds` is its asymptotic form: the
logarithm of `F (2n+1) / (27^n n!)` has the exact order `-n^(1/3)`.
-/

namespace Stretched

open PetalCyclic PetalUpper Real Filter

/-- The exponent of the polynomial loss, about 10.257. -/
noncomputable def loss : ℝ := 6 * log 2 / log (3/2)

/-- Explicit bounds for the number `F (2n+1)` of cancellable permutations of `2n+1` entries,
for every `n`. -/
theorem count (n : ℕ) :
    (2*n+1 : ℝ)^(1 - loss) * (27^n * n.factorial * exp (-20 * (n:ℝ)^((1:ℝ)/3))) ≤ F (2*n+1) ∧
    (F (2*n+1) : ℝ) ≤
      3 * exp 6 * (2*n+1)^2 * 27^n * n.factorial * exp (-2 * (n:ℝ)^((1:ℝ)/3)) := by
  refine ⟨?_, StretchUpper.F_two n⟩
  have hN : (0:ℝ) < 2*n+1 := by positivity
  have h := StretchAlt.words_sharp n
  have h₃ : (2*n+1 : ℝ) * L n ≤ F (2*n+1) := by exact_mod_cast (cut_bounds n).1
  calc
    _ ≤ (2*n+1 : ℝ)^(1 - loss) * stageCount 0 1 n :=
      mul_le_mul_of_nonneg_left (StretchLower.stageCount_lower_explicit n) (by positivity)
    _ = (2*n+1 : ℝ) * ((2*n+1 : ℝ)^(-loss) * stageCount 0 1 n) := by
      rw [sub_eq_add_neg, rpow_add hN, rpow_one, mul_assoc]
    _ ≤ (2*n+1 : ℝ) * L n := mul_le_mul_of_nonneg_left h hN.le
    _ ≤ _ := h₃

/-- Logarithms are small against the cube root. -/
private theorem log_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, log (2*n+1) ≤ c * (n:ℝ)^((1:ℝ)/3) := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).bound
    (show 0 < c/3 by positivity)
  have ht : Tendsto (fun n : ℕ => (2*n+1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  filter_upwards [ht.eventually h, eventually_ge_atTop 1] with n hn h₁
  have h₂ : (1:ℝ) ≤ n := by exact_mod_cast h₁
  have h₃ : (2*n+1 : ℝ)^((1:ℝ)/3) ≤ 3 * (n:ℝ)^((1:ℝ)/3) := by
    calc
      _ ≤ (3*n : ℝ)^((1:ℝ)/3) := rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 3^((1:ℝ)/3) * (n:ℝ)^((1:ℝ)/3) := mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  rw [norm_of_nonneg (show 0 ≤ (2*n+1 : ℝ)^((1:ℝ)/3) by positivity)] at hn
  calc
    _ ≤ c/3 * (2*n+1 : ℝ)^((1:ℝ)/3) := (le_norm_self _).trans hn
    _ ≤ c/3 * (3 * (n:ℝ)^((1:ℝ)/3)) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by ring

/-- For large `n` the logarithm of `F (2n+1) / (27^n n!)` is between `-21 n^(1/3)` and
`-n^(1/3)`. -/
theorem log_bounds : ∀ᶠ n : ℕ in atTop,
    -21 * (n:ℝ)^((1:ℝ)/3) ≤ log (F (2*n+1) / (27^n * n.factorial)) ∧
      log (F (2*n+1) / (27^n * n.factorial)) ≤ -(n:ℝ)^((1:ℝ)/3) := by
  have hl : 0 < loss := div_pos (by positivity) (log_pos (by norm_num))
  have hbig : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [log_small (show 0 < 1/loss by positivity),
    log_small (show (0:ℝ) < 1/4 by norm_num), hbig.eventually_ge_atTop (2 * log (3 * exp 6))] with n h₁ h₂ h₃
  have hN : (0:ℝ) < 2*n+1 := by positivity
  have hD : (0:ℝ) < 27^n * n.factorial := by positivity
  have hlog : 0 ≤ log (2*n+1 : ℝ) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨lo, up⟩ := count n
  have lo' : (2*n+1 : ℝ)^(1 - loss) * exp (-20 * (n:ℝ)^((1:ℝ)/3)) ≤
      F (2*n+1) / (27^n * n.factorial) := by
    rw [le_div_iff₀ hD]
    linarith
  have hF : 0 < (F (2*n+1) : ℝ) / (27^n * n.factorial) := lt_of_lt_of_le (by positivity) lo'
  have up' : (F (2*n+1) : ℝ) / (27^n * n.factorial) ≤
      3 * exp 6 * (2*n+1)^2 * exp (-2 * (n:ℝ)^((1:ℝ)/3)) := by
    rw [div_le_iff₀ hD]
    linarith
  constructor
  · have h := log_le_log (by positivity) lo'
    rw [log_mul (by positivity) (by positivity), log_rpow hN, log_exp] at h
    have h₄ : loss * log (2*n+1 : ℝ) ≤ (n:ℝ)^((1:ℝ)/3) := by
      have := mul_le_mul_of_nonneg_left h₁ hl.le
      rwa [← mul_assoc, mul_one_div_cancel hl.ne', one_mul] at this
    linarith
  · have h := log_le_log hF up'
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_exp] at h
    push_cast at h
    linarith

end Stretched
