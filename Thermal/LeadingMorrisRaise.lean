/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingMorrisAngular

@[expose] public section

/-!
# The Morris recurrence under a real positive circular interaction

Use angular adjointness in the original, nonsmoothed weight. The factor
on the left can be transferred to the right using only |zᵢ| = 1.
-/

open MeasureTheory Finset MvPolynomial Thermal.Polynomial Thermal.Weighted Thermal.Angle
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Morris

variable {n : ℕ} {γ : ℝ}

/-- Real part of the pairing of two powers of the characteristic polynomial. -/
def mixed (ν : Measure Circle) (γ : ℝ) (n b a : ℕ) : ℝ :=
  (pairing ν γ (full n b) (full n a)).re

theorem mixed_swap (ν : Measure Circle) (γ : ℝ) (n b a : ℕ) :
    mixed ν γ n b a = mixed ν γ n a b := by
  unfold mixed
  rw [← pairing_conj, Complex.conj_re]

private theorem pairing_sub (ν : Measure Circle) [IsFiniteMeasure ν] (hγ : 0 ≤ γ)
    (p q r : MvPolynomial (Fin n) ℂ) :
    pairing ν γ p (q - r) = pairing ν γ p q - pairing ν γ p r := by
  unfold pairing
  simp_rw [map_sub, mul_sub]
  exact integral_sub (pairing_integrable ν hγ p q) (pairing_integrable ν hγ p r)

private theorem transfer (ν : Measure Circle) [IsFiniteMeasure ν] (hγ : 0 ≤ γ)
    (i : Fin n) (p q : MvPolynomial (Fin n) ℂ) :
    pairing ν γ p ((1 - X i) * q) = pairing ν γ (-(1 - X i) * p) (X i * q) := by
  rw [sub_mul, one_mul, pairing_sub ν hγ, neg_sub, sub_mul, one_mul]
  conv_rhs => rw [← pairing_conj, pairing_sub ν hγ, map_sub, pairing_conj, pairing_conj, pairing_X]

private theorem pairing_scale (ν : Measure Circle) (γ : ℝ)
    (p q : MvPolynomial (Fin n) ℂ) (c : ℂ) :
    pairing ν γ p (c • q) = c * pairing ν γ p q := by
  unfold pairing
  rw [← integral_const_mul, smul_eq_C_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [map_mul, eval_C]; ring)

variable (ν : Measure Circle) [ν.IsHaarMeasure]

private theorem angular_transfer (hγ : 0 < γ) (i : Fin n) (b : ℕ)
    (q : MvPolynomial (Fin n) ℂ) :
    pairing ν γ (full n b) (angular (γ : ℂ) i ((1 - X i) * q)) =
      b * pairing ν γ (full n b) q := by
  rw [← angular_adjoint ν hγ, transfer ν hγ.le, neg_mul, angular_full]
  have hb : -(-(b : MvPolynomial (Fin n) ℂ) * X i * full n b) =
      (b : ℂ) • (X i * full n b) := by
    rw [smul_eq_C_mul, map_natCast]; ring
  rw [hb, ← pairing_conj, pairing_scale, map_mul, map_natCast, pairing_conj, pairing_X]

private theorem mark_step (hγ : 0 < γ) (a b : ℕ) {i : Fin n}
    {s : Finset (Fin n)} (hi : i ∉ s) :
    (pairing ν γ (full n b) (marks (insert i s) * full n a)).re =
      ((a + 1 + γ * (n - (insert i s).card : ℕ) + b) /
        (a + 1 + γ * (n - (insert i s).card : ℕ))) *
      (pairing ν γ (full n b) (marks s * full n a)).re := by
  have h := angular_transfer ν hγ i b (marks s * full n a)
  rw [← mul_assoc, ← marks_insert hi, angular_mark hi, pairing_scale] at h
  have he := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.natCast_re,
    Complex.add_re, Complex.one_re, Complex.neg_im, Complex.add_im, Complex.one_im,
    Complex.ofReal_im, Complex.natCast_im, Complex.mul_im, mul_zero, zero_mul, add_zero, sub_zero,
    neg_zero] at he
  rw [marks_insert hi, mul_assoc, sub_mul, one_mul, pairing_sub ν hγ.le, Complex.sub_re]
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith only [he]

private theorem mark_all (hγ : 0 < γ) (a b k : ℕ)
    (s : Finset (Fin n)) (hk : n - s.card = k) :
    mixed ν γ n b (a + 1) =
      (∏ j ∈ range k, (a + 1 + γ * j + b) / (a + 1 + γ * j)) *
        (pairing ν γ (full n b) (marks s * full n a)).re := by
  induction k generalizing s with
  | zero =>
    have hs : s = univ := eq_of_subset_of_card_le (subset_univ s)
      (by rw [card_univ, Fintype.card_fin]; omega)
    subst s
    simp [mixed, full, pow_succ']
  | succ k ih =>
    have hs : s ≠ univ := by
      rintro rfl
      simp at hk
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra! h
      exact hs (Finset.eq_univ_of_forall h)
    have he : n - (insert i s).card = k := by rw [card_insert_of_notMem hi]; omega
    rw [ih _ he, mark_step ν hγ a b hi, he, prod_range_succ, mul_assoc]

/-- Raise the holomorphic exponent by one. Conjugation raises the other exponent. -/
theorem mixed_succ (hγ : 0 < γ) (n a b : ℕ) :
    mixed ν γ n b (a + 1) =
      (∏ j ∈ range n, (a + 1 + γ * j + b) / (a + 1 + γ * j)) * mixed ν γ n b a := by
  simpa [marks, mixed] using mark_all ν hγ a b n (∅ : Finset (Fin n)) (by simp)

end Thermal.Stability.Rate.Leading.Morris
