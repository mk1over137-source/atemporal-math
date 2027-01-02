/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.OuterDefs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

public section

/-!
# Exponentiation of one-sided Fourier series

The weight k+1 is submultiplicative under addition of indices. It controls
both the coefficients and their first moments throughout the exponential
series, so that no formal interchange of divergent sums is needed.
-/

open Filter Topology NormedSpace

noncomputable section

namespace Thermal.Outer

private def mass (a : ℕ → ℂ) (k : ℕ) := ((k : ℝ) + 1) * ‖a k‖

private theorem mass_nonneg (a : ℕ → ℂ) : 0 ≤ mass a :=
  fun _ => mul_nonneg (by positivity) (norm_nonneg _)

private theorem mass_le (a : ℕ → ℂ) (k : ℕ) : ‖a k‖ ≤ mass a k := by
  unfold mass
  exact le_mul_of_one_le_left (norm_nonneg _) (by simp)

private theorem summable_mass {f : Circle → ℂ} (s : Series f) :
    Summable (mass s.coeff) := by
  unfold mass
  simpa only [add_mul, one_mul] using s.degree.add s.finite

private def conv (a b : ℕ → ℂ) (k : ℕ) :=
  ∑ j ∈ Finset.HasAntidiagonal.antidiagonal k, a j.1 * b j.2

private theorem mass_conv (a b : ℕ → ℂ) (k : ℕ) :
    mass (conv a b) k ≤ ∑ j ∈ Finset.HasAntidiagonal.antidiagonal k, mass a j.1 * mass b j.2 := by
  unfold mass conv
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hj, Nat.cast_add, mul_mul_mul_comm
    ((j.1 : ℝ) + 1) ‖a j.1‖]
  exact mul_le_mul_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ j.1 * (j.2 : ℝ) by positivity])
    (by positivity)

private theorem conv_bound {a b : ℕ → ℂ} (ha : Summable (mass a)) (hb : Summable (mass b)) :
    Summable (mass (conv a b)) ∧
      (∑' k, mass (conv a b) k) ≤ (∑' k, mass a k) * ∑' k, mass b k := by
  have h := ha.mul_of_nonneg hb (mass_nonneg _) (mass_nonneg _)
  have hh := summable_sum_mul_antidiagonal_of_summable_mul h
  have hs := Summable.of_nonneg_of_le (mass_nonneg _) (mass_conv a b) hh
  rw [ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb h]
  exact ⟨hs, hs.tsum_le_tsum (mass_conv a b) hh⟩

private def powers (a : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun k => if k = 0 then 1 else 0
  | m + 1 => conv (powers a m) a

private theorem powers_bound {a : ℕ → ℂ} (ha : Summable (mass a)) (m : ℕ) :
    Summable (mass (powers a m)) ∧
      (∑' k, mass (powers a m) k) ≤ (∑' k, mass a k) ^ m := by
  induction m with
  | zero =>
    have he : mass (powers a 0) = fun k => if k = 0 then 1 else 0 := by
      ext k
      by_cases hk : k = 0 <;> simp [powers, mass, hk]
    rw [he, pow_zero]
    exact ⟨(hasSum_ite_eq _ _).summable, by simp⟩
  | succ m ih =>
    rw [powers, pow_succ]
    have h := conv_bound ih.1 ha
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right ih.2 (tsum_nonneg (mass_nonneg _)))⟩

private theorem eval_norm {a : ℕ → ℂ} (ha : Summable (mass a)) (z : Circle) :
    Summable fun k : ℕ => ‖a k * (z : ℂ) ^ k‖ := by
  simp only [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (mass_le a) ha

private theorem powers_eval {f : Circle → ℂ} (s : Series f) (z : Circle) (m : ℕ) :
    (∑' k : ℕ, powers s.coeff m k * (z : ℂ) ^ k) = f z ^ m := by
  induction m with
  | zero =>
    simp [powers, ite_mul]
  | succ m ih =>
    rw [pow_succ, ← ih, ← (s.eval z).tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (eval_norm (powers_bound (summable_mass s) m).1 z) (eval_norm (summable_mass s) z)]
    refine tsum_congr fun k => ?_
    rw [powers, conv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hj, pow_add]
    ring

private def expTerm (a : ℕ → ℂ) (m k : ℕ) := powers a m k / (m.factorial : ℂ)

private theorem term_mass (a : ℕ → ℂ) (m k : ℕ) :
    mass (expTerm a m) k = mass (powers a m) k / (m.factorial : ℝ) := by
  rw [mass, expTerm, norm_div, Complex.norm_natCast, mass, mul_div_assoc]

private theorem term_summable {a : ℕ → ℂ} (ha : Summable (mass a)) :
    Summable (fun t : ℕ × ℕ => mass (expTerm a t.1) t.2) := by
  have h (m : ℕ) : Summable (mass (expTerm a m)) := by
    exact ((powers_bound ha m).1.div_const _).congr (fun k => (term_mass a m k).symm)
  refine (summable_prod_of_nonneg (fun _ => mass_nonneg _ _)).mpr ⟨h, ?_⟩
  refine Summable.of_nonneg_of_le (fun m => tsum_nonneg (mass_nonneg _)) ?_
    (norm_expSeries_div_summable (∑' k, mass a k))
  intro m
  simp only [term_mass, tsum_div_const]
  exact (div_le_div_of_nonneg_right (powers_bound ha m).2 (by positivity)).trans (le_abs_self _)

private def expCoeff (a : ℕ → ℂ) (k : ℕ) := ∑' m, expTerm a m k

private theorem exp_mass {a : ℕ → ℂ} (ha : Summable (mass a)) :
    Summable (mass (expCoeff a)) := by
  have h := (term_summable ha).prod_symm
  refine Summable.of_nonneg_of_le (mass_nonneg _) ?_ h.prod
  intro k
  have ht := Summable.of_nonneg_of_le (fun m : ℕ => norm_nonneg (expTerm a m k))
    (fun m => mass_le (expTerm a m) k) (h.prod_factor k)
  change mass (expCoeff a) k ≤ ∑' m, mass (expTerm a m) k
  simp only [mass, expCoeff, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht) (by positivity)

private theorem eval_expTerm {f : Circle → ℂ} (s : Series f) (z : Circle) :
    Summable (Function.uncurry
      (fun m k : ℕ => expTerm s.coeff m k * (z : ℂ) ^ k)) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (term_summable (summable_mass s))
  rintro ⟨m, k⟩
  simp only [Function.uncurry_apply_pair, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
  exact mass_le (expTerm s.coeff m) k

private theorem exp_eval {f : Circle → ℂ} (s : Series f) (z : Circle) :
    (∑' k : ℕ, expCoeff s.coeff k * (z : ℂ) ^ k) = Complex.exp (f z) := by
  rw [Complex.exp_eq_exp_ℂ, ← (expSeries_div_hasSum_exp (f z)).tsum_eq]
  simp only [expCoeff, ← tsum_mul_right]
  rw [(eval_expTerm s z).tsum_comm]
  refine tsum_congr fun m => ?_
  rw [← powers_eval s z m, ← tsum_div_const]
  exact tsum_congr fun k => div_mul_eq_mul_div _ _ _

/-- Absolute convergence up to the first derivative is preserved by exponentiation. -/
def Series.exponential {f : Circle → ℂ} (s : Series f) : Series (fun z => Complex.exp (f z)) := by
  have hm := exp_mass (summable_mass s)
  refine ⟨expCoeff s.coeff, ?_, ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (mass_le _) hm
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hm
    exact mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)
  · intro z
    rw [← exp_eval s z]
    exact (eval_norm hm z).of_norm.hasSum

/-- Negate the logarithm without changing either convergence condition. -/
@[expose] def Series.neg {f : Circle → ℂ} (s : Series f) : Series (fun z => -f z) where
  coeff k := -s.coeff k
  finite := by simpa only [norm_neg] using s.finite
  degree := by simpa only [norm_neg] using s.degree
  eval z := by simpa only [neg_mul] using (s.eval z).neg

end Thermal.Outer
