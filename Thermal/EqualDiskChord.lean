/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskJacobian

@[expose] public section

/-!
# Chord lengths and logarithmic pair energies under the disk automorphism
-/

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

open Finset

variable {a : ℂ} {n : ℕ}

theorem shift_left (ha : ‖a‖ < 1) : Function.LeftInverse
    (shift (a := -a) (by rwa [norm_neg])) (shift ha) := by
  intro z
  apply Subtype.ext
  change phi (-a) (phi a (z : ℂ)) = (z : ℂ)
  have hd : 1 - (-a) * phi a (z : ℂ) ≠ 0 :=
    denominator (by rwa [norm_neg]) (Circle.norm_coe (shift ha z)).le
  rw [phi, div_eq_iff hd, map_neg]
  have hz := denominator ha (Circle.norm_coe z).le
  unfold phi
  apply mul_right_cancel₀ hz
  rw [sub_mul, div_mul_cancel₀ _ hz, mul_assoc (z : ℂ), sub_mul, mul_assoc (-a),
    div_mul_cancel₀ _ hz]
  ring

theorem shifts_left (ha : ‖a‖ < 1) : Function.LeftInverse
    (shifts (a := -a) (n := n) (by rwa [norm_neg])) (shifts ha) :=
  fun _ => funext fun _ => shift_left ha _

private theorem difference (ha : ‖a‖ < 1) (z w : Circle) :
    phi a z - phi a w = ((1 - ‖a‖^2 : ℝ) : ℂ) * ((z : ℂ) - w) /
      ((1 - a * z) * (1 - a * w)) := by
  have hz := denominator ha (Circle.norm_coe z).le
  have hw := denominator ha (Circle.norm_coe w).le
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.mul_conj']
  unfold phi
  rw [div_sub_div _ _ hz hw]
  congr 1
  ring

theorem chord (ha : ‖a‖ < 1) (z w : Circle) :
    dist (shift ha z) (shift ha w) =
      (1 - ‖a‖^2) * dist z w / (‖1 - a * (z : ℂ)‖ * ‖1 - a * (w : ℂ)‖) := by
  change dist (phi a (z : ℂ)) (phi a (w : ℂ)) = _ * dist (z : ℂ) (w : ℂ) / _
  rw [dist_eq_norm, dist_eq_norm, difference ha, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (numerator ha).le]

theorem log_K (ha : ‖a‖ < 1) (z : Circle) :
    log (K a z) = log (1 - ‖a‖^2) - 2 * log ‖1 - a * (z : ℂ)‖ := by
  rw [K, log_div (numerator ha).ne' (pow_ne_zero 2
      (norm_ne_zero_iff.mpr (denominator ha (Circle.norm_coe z).le))), log_pow, Nat.cast_ofNat]

theorem log_chord (ha : ‖a‖ < 1) {z w : Circle} (hzw : z ≠ w) :
    -log (dist (shift ha z) (shift ha w)) =
      -log (dist z w) - (log (K a z) + log (K a w)) / 2 := by
  have hd (u : Circle) := norm_ne_zero_iff.mpr (denominator ha (Circle.norm_coe u).le)
  have h := (dist_pos.mpr hzw).ne'
  have hn := (numerator ha).ne'
  rw [chord ha, log_div (mul_ne_zero hn h) (mul_ne_zero (hd z) (hd w)), log_mul hn h,
    log_mul (hd z) (hd w), log_K ha, log_K ha]
  ring

theorem pair_change (ha : ‖a‖ < 1) {x : Fin n → Circle} (hx : Function.Injective x) :
    2 * pairSum (shifts ha x) = 2 * pairSum x - (n - 1 : ℝ) * log (jac a x) := by
  have hc : (∑ i, ∑ j ∈ univ.erase i, (log (K a (x i)) + log (K a (x j))) / 2) =
      (n - 1 : ℝ) * log (jac a x) := by
    rw [log_jac ha]
    simp only [sum_erase_eq_sub (mem_univ _), ← sum_div, sum_sub_distrib, sum_add_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    ring
  rw [← Cayley.ordered_sum, ← Cayley.ordered_sum, ← hc, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j hj => log_chord ha (hx.ne (ne_of_mem_erase hj).symm)

end Thermal.Mobius
