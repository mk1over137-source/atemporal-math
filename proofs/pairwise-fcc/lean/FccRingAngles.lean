module

public import FccGoelHex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Angles in the contact circle

All angles are real numbers in radians. Comparisons on the second semicircle
use the complement in a full turn, so that cosine is compared on its principal
branch. The last lemma treats the equality case for a maximal ordinary gap.
-/

@[expose] public section

noncomputable section

open Real

namespace Fcc.Goel.Ring

/-- Projected angular separation of two touching neighbours. -/
def alpha : ℝ := arccos (1 / 3)

/-- Strict lower threshold for a gap between noncontacting neighbours. -/
def beta : ℝ := arccos (-1 / 6)

/-- Half the remainder after two contact angles. -/
def ordinary : ℝ := π - alpha

/-- Remainder after three contact angles. -/
def exceptional : ℝ := 2 * π - 3 * alpha

/-- Contact cosine on the projected circle. -/
theorem cos_alpha : cos alpha = 1 / 3 :=
  cos_arccos (by norm_num) (by norm_num)

/-- Positive sine of the contact angle. -/
theorem sin_alpha : sin alpha = 2 * √2 / 3 := by
  rw [alpha, sin_arccos, sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
  rw [div_pow, div_pow, mul_pow, sq_sqrt (by norm_num)]
  norm_num

/-- Cosine threshold on the projected circle. -/
theorem cos_beta : cos beta = -1 / 6 :=
  cos_arccos (by norm_num) (by norm_num)

/-- Positive sine at the threshold. -/
theorem sin_beta : sin beta = √35 / 6 := by
  rw [beta, sin_arccos, sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
  rw [div_pow, div_pow, sq_sqrt (by norm_num)]
  norm_num

/-- Supplementary angles have opposite cosines. -/
theorem cos_ordinary : cos ordinary = -1 / 3 := by
  rw [ordinary, cos_pi_sub, cos_alpha, neg_div]

/-- The ordinary angle has the same sine as the contact angle. -/
theorem sin_ordinary : sin ordinary = 2 * √2 / 3 := by
  rw [ordinary, sin_pi_sub, sin_alpha]

/-- Exceptional cosine from the triple-angle identity. -/
theorem cos_exceptional : cos exceptional = -23 / 27 := by
  rw [exceptional, cos_two_pi_sub, cos_three_mul, cos_alpha]
  norm_num

/-- The exceptional angle has positive sine. -/
theorem sin_exceptional : sin exceptional = 10 * √2 / 27 := by
  rw [exceptional, sin_two_pi_sub, show 3 * alpha = 2 * alpha + alpha by ring,
    sin_add, sin_two_mul, cos_two_mul, sin_alpha, cos_alpha]
  ring

/-- Only the reversed order needs to place both arguments on the principal branch. -/
private theorem lt_of_cos_lt {x y : ℝ} (hx : x ≤ π) (hy : 0 ≤ y) (hc : cos y < cos x) :
    x < y := by
  by_contra! h
  exact hc.not_ge (cos_le_cos_of_nonneg_of_le_pi hy hx h)

/-- The projected contact angle exceeds a sixth of a full turn. -/
theorem pi_div_three_lt_alpha : π / 3 < alpha := by
  apply lt_of_cos_lt (y := alpha) (by linarith [pi_pos]) (arccos_nonneg _)
  rw [cos_alpha, cos_pi_div_three]
  norm_num

/-- Contact angles are acute. -/
theorem alpha_lt_pi_div_two : alpha < π / 2 :=
  arccos_lt_pi_div_two.mpr (by norm_num)

/-- The threshold for a noncontact is obtuse. -/
theorem pi_div_two_lt_beta : π / 2 < beta :=
  pi_div_two_lt_arccos.mpr (by norm_num)

/-- Endpoint of the ordinary gap range. -/
private theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three, neg_div]

/-- The threshold lies below a third of a full turn. -/
theorem beta_lt_two_pi_div_three : beta < 2 * π / 3 := by
  apply lt_of_cos_lt (x := beta) (arccos_le_pi _) (by positivity)
  rw [cos_beta, cos_two_pi_div_three]
  norm_num

/-- Four contact angles leave a remainder strictly between the contact angle
and the threshold, by the cosine double-angle formula applied twice. -/
theorem cos_four_alpha : cos (4 * alpha) = 17 / 81 := by
  rw [show 4 * alpha = 2 * (2 * alpha) by ring, cos_two_mul, cos_two_mul, cos_alpha]
  norm_num

/-- Five contact angles fall short of a full turn. -/
theorem five_alpha_lt : 5 * alpha < 2 * π := by
  have h : alpha < 2 * π - 4 * alpha := by
    apply lt_of_cos_lt (x := alpha) (arccos_le_pi _) (by linarith [alpha_lt_pi_div_two])
    rw [cos_two_pi_sub, cos_four_alpha, cos_alpha]
    norm_num
  linarith

/-- A fifth gap above the threshold cannot follow four contact angles. -/
theorem four_alpha_add_beta_gt : 2 * π < 4 * alpha + beta := by
  have h : 2 * π - 4 * alpha < beta := by
    apply lt_of_cos_lt (y := beta) (by linarith [pi_div_three_lt_alpha, pi_pos]) (arccos_nonneg _)
    rw [cos_two_pi_sub, cos_four_alpha, cos_beta]
    norm_num
  linarith

/-- Triple threshold cosine. -/
theorem cos_three_beta : cos (3 * beta) = 13 / 27 := by
  rw [cos_three_mul, cos_beta]
  norm_num

/-- Even a single contact angle and three thresholds exceed a full turn. -/
theorem alpha_add_three_beta_gt : 2 * π < alpha + 3 * beta := by
  have h : 2 * π - 3 * beta < alpha := by
    apply lt_of_cos_lt (y := alpha) (by linarith [pi_div_two_lt_beta, pi_pos]) (arccos_nonneg _)
    rw [cos_two_pi_sub, cos_three_beta, cos_alpha]
    norm_num
  linarith

/-- Cosine of two contact angles plus the threshold. -/
theorem cos_two_alpha_add_beta : cos (2 * alpha + beta) = (7 - 4 * √70) / 54 := by
  rw [cos_add, cos_two_mul, sin_two_mul, cos_alpha, sin_alpha, cos_beta, sin_beta,
    show (70 : ℝ) = 2 * 35 by norm_num, Real.sqrt_mul (by norm_num)]
  ring

/-- After two contact angles and one threshold, the remaining gap is below
a third of a full turn. -/
theorem two_alpha_add_beta_gt : 4 * π / 3 < 2 * alpha + beta := by
  have h : 2 * π - (2 * alpha + beta) < 2 * π / 3 := by
    apply lt_of_cos_lt (by linarith [pi_div_three_lt_alpha, pi_div_two_lt_beta, pi_pos])
      (by positivity)
    rw [cos_two_pi_sub, cos_two_alpha_add_beta, cos_two_pi_div_three]
    have hb : √70 < 17 / 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  linarith

/-- Bounds for the projected cosine of either ordinary gap before the two
gaps have been shown equal. -/
theorem cos_of_ordinary_range {x : ℝ} (lo : beta < x) (hi : x < 2 * π / 3) :
    -1 / 2 < cos x ∧ cos x < -1 / 6 := by
  have hβ : 0 ≤ beta := arccos_nonneg _
  have hπ : 2 * π / 3 ≤ π := by linarith [pi_pos]
  rw [← cos_two_pi_div_three, ← cos_beta]
  exact ⟨cos_lt_cos_of_nonneg_of_le_pi (hβ.trans lo.le) hπ hi,
    cos_lt_cos_of_nonneg_of_le_pi hβ (hi.le.trans hπ) lo⟩

/-- The projected sine stays strictly above its value at the upper endpoint. -/
theorem sin_of_ordinary_range {x : ℝ} (lo : beta < x) (hi : x < 2 * π / 3) :
    √3 / 2 < sin x ∧ sin x ≤ 1 := by
  refine ⟨?_, sin_le_one _⟩
  rw [← sin_pi_div_three, ← sin_pi_sub x]
  apply sin_lt_sin_of_lt_of_le_pi_div_two
  · linarith [pi_pos]
  · linarith [pi_div_two_lt_beta]
  · linarith

/-- Transfer the contact equation to the half angles. Their two positive
sines justify cancellation. -/
private theorem half_angle_relation {a b : ℝ} (ha : 0 < sin a) (hb : 0 < sin b)
    (h : (1 - cos (2 * a)) * (1 - cos (2 * b)) = 2 * sin (2 * a) * sin (2 * b)) :
    3 * cos (a + b) = -cos (a - b) := by
  rw [cos_two_mul_eq_one_sub, cos_two_mul_eq_one_sub, sin_two_mul, sin_two_mul] at h
  have he : sin a * sin b = 2 * cos a * cos b := by
    apply mul_left_cancel₀ (show 4 * sin a * sin b ≠ 0 by positivity)
    linear_combination h
  rw [cos_add, cos_sub]
  linear_combination -2 * he

/-- A maximal ordinary gap and its partner across a contact must both equal
the mean. The last inequality encodes maximality over the other gap at the
second vertex. -/
theorem ordinary_pair_eq {x y : ℝ} (xl : beta < x) (xu : x < 2 * π / 3) (yl : beta < y)
    (yu : y < 2 * π / 3) (h : (1 - cos x) * (1 - cos y) = 2 * sin x * sin y)
    (hs : 2 * ordinary ≤ x + y) : x = ordinary ∧ y = ordinary := by
  have hβ : 0 < beta := pi_div_two_pos.trans pi_div_two_lt_beta
  have hx : 0 < sin (x / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hy : 0 < sin (y / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hr := half_angle_relation hx hy (by
    rw [show 2 * (x / 2) = x by ring, show 2 * (y / 2) = y by ring]
    exact h)
  have hd : 0 ≤ ordinary := by unfold ordinary; linarith [alpha_lt_pi_div_two, pi_pos]
  have hu : x / 2 + y / 2 ≤ π := by linarith [pi_pos]
  have hl : ordinary ≤ x / 2 + y / 2 := by linarith
  have hc := cos_le_cos_of_nonneg_of_le_pi hd hu hl
  have he : cos (x / 2 + y / 2) = cos ordinary := by
    linarith only [hc, hr, cos_ordinary, cos_le_one (x / 2 - y / 2)]
  have hs' := injOn_cos ⟨hd.trans hl, hu⟩ ⟨hd, hl.trans hu⟩ he
  have hd' : x / 2 - y / 2 = 0 :=
    (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp
      (by linarith only [hr, he, cos_ordinary])
  constructor <;> linarith only [hs', hd']

end Fcc.Goel.Ring
