/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingMorrisCoefficient
public import Thermal.LeadingBalanced

@[expose] public section

/-!
# Changes of variables at a common pole

In the frame pointing to the opposite pole, the cross interaction becomes
a plain chord times a factor depending on only its second argument.
The same one-coordinate factor occurs in the Poisson density ratio.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

variable {a : ℂ}

/-- A boundary shift extended outside the open disk for sequential limits. -/
def move (a : ℂ) (z : Circle) : Circle :=
  if ha : ‖a‖ < 1 then shift ha z else z

theorem move_eq (ha : ‖a‖ < 1) : move a = shift ha := by
  funext z
  rw [move, dite_eq_left ha]

theorem move_continuous (a : ℂ) : Continuous (move a) := by
  by_cases ha : ‖a‖ < 1
  · rw [move_eq ha]; exact shift_continuous ha
  · unfold move
    simp only [dite_eq_right ha]
    exact continuous_id

/-- The modulus in the denominator of the disk automorphism. -/
def den (a : ℂ) (z : Circle) : ℝ := ‖1 - a * (z : ℂ)‖

theorem den_pos (ha : ‖a‖ < 1) (z : Circle) : 0 < den a z := pole_denom ha z

theorem den_continuous (a : ℂ) : Continuous (den a) := by unfold den; fun_prop

theorem opposite (ha : ‖a‖ < 1) : ‖-a‖ < 1 := by rwa [norm_neg]

/-- Single-coordinate factor remaining after a common shift. -/
def stretch (a : ℂ) (z : Circle) : ℝ :=
  (1 + ‖a‖ ^ 2) / (den a z * den a (move a z))

theorem stretch_pos (ha : ‖a‖ < 1) (z : Circle) : 0 < stretch a z :=
  div_pos (by positivity) (mul_pos (den_pos ha z) (den_pos ha _))

theorem stretch_continuous (ha : ‖a‖ < 1) : Continuous (stretch a) :=
  continuous_const.div ((den_continuous a).mul ((den_continuous a).comp (move_continuous a)))
    fun z => (mul_pos (den_pos ha z) (den_pos ha _)).ne'

/-- The additive depth factor after removing one power of 1−|a|. -/
def adjust (a : ℂ) : ℝ := (1 + ‖a‖) / (1 + ‖a‖ ^ 2)

theorem adjust_pos (a : ℂ) : 0 < adjust a := by unfold adjust; positivity

theorem den_inverse (ha : ‖a‖ < 1) (z : Circle) :
    den (-a) (move a z) = (1 - ‖a‖ ^ 2) / den a z := by
  have hd := denominator ha (Circle.norm_coe z).le
  have he : 1 - -a * phi a z = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - a * z) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.mul_conj']
    rw [phi]
    field_simp
    ring
  rw [move_eq ha]
  change ‖1 - -a * phi a z‖ = _
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg (numerator ha).le]
  rfl

theorem cross_same (ha : ‖a‖ < 1) (u v : Circle) :
    crossFactor a (-a) (move a u) (move a v) = dist u v * stretch a v := by
  have hu := den_pos ha u
  have hv := den_pos ha v
  have hw := den_pos ha (move a v)
  have hn := numerator ha
  have he : dist (move a u) (move a v) =
      (1 - ‖a‖ ^ 2) * dist u v / (den a u * den a v) := by
    rw [move_eq ha]; exact chord ha u v
  rw [crossFactor, pole_opposite, he]
  change _ / (den (-a) (move a u) * den a (move a v)) = _
  rw [den_inverse ha, stretch]
  field_simp

theorem cross_same_neg (ha : ‖a‖ < 1) (u v : Circle) :
    crossFactor a (-a) (move (-a) u) (move (-a) v) = dist u v * stretch (-a) u := by
  have h := cross_same (opposite ha) v u
  rw [dist_comm, neg_neg] at h
  rw [← h, crossFactor, crossFactor, pole_opposite, dist_comm]
  have hp := pole_opposite (-a)
  rw [neg_neg, norm_neg] at hp
  rw [hp, mul_comm ‖1 - -a * (move (-a) u : ℂ)‖]

/-- Wrong-pole Poisson cost in the frame with a common pole. -/
theorem density_ratio (ha : ‖a‖ < 1) (z : Circle) :
    poissonP a (move a z) / poissonP (-a) (move a z) =
      ((1 - ‖a‖) * adjust a * stretch a z) ^ 2 := by
  have hu := den_pos ha z
  have hv := den_pos ha (move a z)
  have hn := numerator ha
  rw [poissonP, poissonP, mul_div_mul_left _ _ (inv_ne_zero two_pi_pos.ne'), K, K, norm_neg]
  change ((1 - ‖a‖ ^ 2) / den a (move a z) ^ 2) /
    ((1 - ‖a‖ ^ 2) / den (-a) (move a z) ^ 2) = _
  rw [den_inverse ha, adjust, stretch]
  field_simp
  ring

theorem kernel_cancel (ha : ‖a‖ < 1) (z : Circle) :
    K a z * K (-a) (move a z) = 1 := by
  rw [K, K, norm_neg]
  change ((1 - ‖a‖ ^ 2) / den a z ^ 2) * ((1 - ‖a‖ ^ 2) / den (-a) (move a z) ^ 2) = _
  have hu := den_pos ha z
  have hn := numerator ha
  rw [den_inverse ha]
  field_simp

end Thermal.Stability.Rate.Leading.Cap
