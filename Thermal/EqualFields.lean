/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskMeasure
public import Thermal.PotentialLog

@[expose] public section

/-!
# Explicit harmonic fields and cost for a finite list of poles
-/

open MeasureTheory MvPolynomial Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Mobius

variable {n : ℕ}

open Thermal.Poisson Real

variable {s : ℝ} {t : ℕ → ℂ} {a : Fin n → ℂ}

theorem inside {w : ℂ} (hw : ‖w‖ < 1) (hs : 0 < s) :
    ‖w * (Real.exp (-s) : ℂ)‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (radius_lt hs).le) hw

theorem scale_exp (s : ℝ) (k : ℕ) :
    Real.exp (-((k : ℝ) + 1) * s) = Real.exp (-s) ^ (k+1) := by
  rw [← Real.exp_natCast_mul]
  push_cast
  ring_nf

private theorem scaled (he : ∀ k, t k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1)) (s : ℝ) (k : ℕ) :
    abelMode t s k = (∑ i, (a i * (Real.exp (-s) : ℂ)) ^ (k+1)) / ((k:ℂ)+1) := by
  rw [abelMode, scale_exp, Complex.real_smul, Complex.ofReal_pow, he]
  simp only [mul_pow, ← Finset.sum_mul]
  ring

private theorem logs {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (z ^ (k+1) / ((k:ℂ)+1)).re) (-log ‖1 - z‖) := by
  simpa only [Complex.neg_re, Complex.log_re] using
    Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hz)

theorem many_V (ha : ∀ i, ‖a i‖ < 1)
    (he : ∀ k, t k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1)) (hs : 0 < s) (z : Circle) :
    V t s z = ∑ i, -log ‖1 - a i * (Real.exp (-s) : ℂ) * (z : ℂ)‖ := by
  let b := fun i => a i * (Real.exp (-s) : ℂ)
  have hz (i) : ‖b i * (z : ℂ)‖ < 1 := by
    rw [norm_mul, Circle.norm_coe, mul_one]
    exact inside (ha i) hs
  rw [V, ite_eq_left hs]
  have h := hasSum_sum (s := Finset.univ)
    (f := fun i (k : ℕ) => ((b i * (z:ℂ)) ^ (k+1) / ((k:ℂ)+1)).re)
    (a := fun i => -log ‖1 - b i * (z:ℂ)‖) (fun i _ => logs (hz i))
  refine Eq.trans (tsum_congr ?_) h.tsum_eq
  intro k
  rw [scaled he, ← Complex.re_sum, ← Finset.sum_div, div_mul_eq_mul_div]
  simp only [b, mul_pow, Finset.sum_mul]

private theorem cost_term (t : ℕ → ℂ) (s : ℝ) (k : ℕ) :
    ((k:ℝ)+1) * ‖t k‖ ^ 2 * exp (-2 * ((k:ℝ)+1) * s) =
      ((k:ℝ)+1) * ‖abelMode t s k‖ ^ 2 := by
  rw [abelMode, norm_smul, Real.norm_of_nonneg (exp_pos _).le,
    show -2 * ((k:ℝ)+1) * s = 2 * (-((k:ℝ)+1) * s) by ring, two_mul, Real.exp_add]
  ring

private theorem norm_sum (b : Fin n → ℂ) (k : ℕ) :
    ((k : ℝ)+1) * ‖(∑ i, b i ^ (k+1)) / ((k:ℂ)+1)‖ ^ 2 =
    ∑ i, ∑ j, ((b i * conj (b j))^(k+1) / ((k:ℂ)+1)).re := by
  have hd : ‖(k:ℂ) + 1‖ = (k:ℝ)+1 := by
    simpa using Complex.norm_real (((k:ℝ)+1)) |>.trans
      (Real.norm_of_nonneg (by positivity))
  have h (z : ℂ) : ((k:ℝ)+1) * ‖z / ((k:ℂ)+1)‖ ^ 2 =
      (z * conj z / ((k:ℂ)+1)).re := by
    rw [norm_div, hd, Complex.mul_conj, Complex.normSq_eq_norm_sq,
       show (k:ℂ)+1 = (((k:ℝ)+1 : ℝ) : ℂ) by push_cast; rfl,
       ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp
  rw [h]
  simp only [map_sum, map_pow, mul_pow, Finset.sum_mul, Finset.mul_sum, Finset.sum_div,
    Complex.re_sum]
  exact Finset.sum_comm

private theorem dseries (b : Fin n → ℂ) (hb : ∀ i, ‖b i‖ < 1) :
    HasSum (fun k : ℕ => ((k:ℝ)+1) * ‖(∑ i, b i ^ (k+1)) / ((k:ℂ)+1)‖ ^ 2)
      (∑ i, ∑ j, -log ‖1 - b i * conj (b j)‖) := by
  simp_rw [norm_sum]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  apply logs
  rw [norm_mul, RCLike.norm_conj]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hb j).le) (hb i)

theorem many_cost (ha : ∀ i, ‖a i‖ < 1)
    (he : ∀ k, t k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1)) (hs : 0 < s) :
    let b := fun i => a i * (exp (-s) : ℂ)
    fourierCost t s = ∑ i, ∑ j, -log ‖1 - b i * conj (b j)‖ := by
  dsimp only [fourierCost]
  simp_rw [cost_term, scaled he]
  exact (dseries _ fun i => inside (ha i) hs).tsum_eq

private theorem geo {b : ℂ} (hb : ‖b‖ < 1) (z : Circle) :
    HasSum (fun k : ℕ => ((b * (z:ℂ)) ^ (k+1)).re) ((K b z - 1) / 2) := by
  let w := b * (z:ℂ)
  have hw : ‖w‖ < 1 := by simp [w, hb]
  have hn : 1 - w ≠ 0 := denominator hb (Circle.norm_coe z).le
  have hk : K b z = poissonKernel 0 w 1 := by simp [K, poissonKernel_def, w]
  have hh : herglotzRieszKernel 0 w 1 = 1 + 2 * ((1-w)⁻¹ * w) := by
    rw [herglotzRieszKernel_def, sub_zero, sub_zero]
    field_simp
    ring
  rw [hk, poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, hh]
  rw [show ((1 + 2 * ((1 - w)⁻¹ * w)).re - 1) / 2 = ((1 - w)⁻¹ * w).re by
    simp [Complex.mul_re]]
  simpa only [w, pow_succ] using Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hw).mul_right w)

theorem scaled_mode (he : ∀ k, t k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1))
    (s : ℝ) (k : ℕ) :
    radialMode t s k = ∑ i, (a i * (exp (-s) : ℂ)) ^ (k+1) := by
  have hu : radialMode t s k = ((k:ℂ)+1) * abelMode t s k := by
    simp only [radialMode, abelMode, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast, mul_assoc]
  have h0 : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [hu, scaled he]
  rw [mul_div_cancel₀ _ h0]

theorem many_p (hn : 0 < n) (ha : ∀ i, ‖a i‖ < 1)
    (he : ∀ k, t k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1)) (hs : 0 < s) (z : Circle) :
    p n t s z = (∑ i, K (a i * (exp (-s) : ℂ)) z) / (n:ℝ) := by
  let b := fun i => a i * (exp (-s) : ℂ)
  have h := hasSum_sum (s := Finset.univ)
    (f := fun i (k : ℕ) => ((b i * (z:ℂ)) ^ (k+1)).re)
    (a := fun i => (K (b i) z - 1) / 2) fun i _ => geo (inside (ha i) hs) z
  have h' : (∑' k, (radialMode t s k * (z:ℂ)^(k+1)).re) = ∑ i, (K (b i) z - 1) / 2 := by
    refine Eq.trans (tsum_congr ?_) h.tsum_eq
    intro k
    rw [scaled_mode he]
    simp only [Finset.sum_mul, Complex.re_sum, b, mul_pow]
  rw [p, ite_eq_left hs, h', ← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  generalize (∑ i, K (a i * (exp (-s) : ℂ)) z) = c
  field_simp
  ring

/-- All three explicit fields in the common-pole case. -/
theorem one_fields (hn : 0 < n) {a : ℂ} (ha : ‖a‖ < 1)
    (he : ∀ k, t k = (n : ℂ) * a^(k+1) / ((k:ℂ)+1)) (hs : 0 < s) :
    let b : ℂ := a * (exp (-s) : ℂ)
    (∀ z : Circle, V t s z = -(n:ℝ) * log ‖1 - b * (z:ℂ)‖) ∧
      (∀ z, p n t s z = K b z) ∧ fourierCost t s = -(n:ℝ)^2 * log (1 - ‖b‖^2) := by
  have hm (k : ℕ) : t k = (∑ _ : Fin n, a^(k+1)) / ((k:ℂ)+1) := by simp [he]
  have hi (_ : Fin n) := ha
  let b : ℂ := a * (exp (-s) : ℂ)
  have hb := numerator (inside ha hs)
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · simp [many_V hi hm hs]
  · rw [many_p hn hi hm hs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (by positivity)]
  · have hn' : ‖1 - b * conj b‖ = 1 - ‖b‖^2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg hb.le]
    rw [many_cost hi hm hs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [b] at hn' ⊢
    rw [hn']
    ring

end Thermal.Mobius
