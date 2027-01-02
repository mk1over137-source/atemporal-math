/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltCross

@[expose] public section

/-!
# One-coordinate bounds for varying intensities

For 0 ≤ a ≤ 1 the power u^a stays between u and one. Thus against
the assigned density, replacing a ratio raised to 1−γ by one costs
at most the absolute intensity discrepancy. No pointwise convergence
or positive lower bound is required of the comparison intensities.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {m : ℕ} {x γ δ r : ℝ} {z : Circle} {s : Circle → ℝ}
  {i j : Fin (m + 1)}

/-- Normalized assigned density at a label. -/
def base (i j : Fin (m + 1)) (x : ℝ) : Circle → ℝ :=
  poissonP (labelled i (poleAt x) (-poleAt x) j)

/-- Full assigned intensity, with the multiplicity on the negative side. -/
def intensityAt (i j : Fin (m + 1)) (x : ℝ) (z : Circle) : ℝ :=
  if j = i then balancedA x z else balancedC m x z

/-- The comparison power for one coordinate, with totalized division. -/
def ratio (i j : Fin (m + 1)) (γ x : ℝ) (s : Circle → ℝ) (z : Circle) : ℝ :=
  (s z / intensityAt i j x z) ^ (1 - γ)

/-- The total squared distance to assigned poles, weighted by both intensities. -/
def tail (m : ℕ) (x : ℝ) (z : Circle) : ℝ :=
  balancedA x z * dist z 1 ^ 2 + balancedC m x z * dist z (-1) ^ 2

/-- An additive envelope for each unmarked coordinate. -/
def error (m : ℕ) (x r : ℝ) (s : Circle → ℝ) (z : Circle) : ℝ :=
  |s z - balancedPool m x z| + (1 + (r ^ 2)⁻¹) * tail m x z

theorem pole_inside (i j : Fin (m + 1)) (hx : 0 ≤ x) :
    ‖labelled i (poleAt x) (-poleAt x) j‖ < 1 :=
  labelled_inside (poleAt_internal hx) (by rw [norm_neg]; exact poleAt_internal hx) i j

theorem base_pos (i j : Fin (m + 1)) (hx : 0 ≤ x) (z : Circle) : 0 < base i j x z :=
  poissonP_pos (pole_inside i j hx) z

theorem base_le (i j : Fin (m + 1)) (hm : 0 < m) (hx : 0 ≤ x) (z : Circle) :
    base i j x z ≤ intensityAt i j x z := by
  unfold base intensityAt labelled
  split
  · exact le_rfl
  exact le_mul_of_one_le_left (poissonP_pos (by rw [norm_neg]; exact poleAt_internal hx) _).le
    (Nat.one_le_cast.mpr hm)

theorem profile_nonneg (m : ℕ) (hx : 0 ≤ x) (z : Circle) :
    0 ≤ balancedA x z ∧ 0 ≤ balancedC m x z :=
  ⟨(poissonP_pos (poleAt_internal hx) _).le, mul_nonneg (Nat.cast_nonneg _)
    (poissonP_pos (by rw [norm_neg]; exact poleAt_internal hx) _).le⟩

theorem tail_nonneg (m : ℕ) (hx : 0 ≤ x) (z : Circle) : 0 ≤ tail m x z :=
  add_nonneg (mul_nonneg (profile_nonneg m hx z).1 (sq_nonneg _))
    (mul_nonneg (profile_nonneg m hx z).2 (sq_nonneg _))

theorem error_nonneg (m : ℕ) (hx : 0 ≤ x) (r : ℝ) (s : Circle → ℝ) (z : Circle) :
    0 ≤ error m x r s z :=
  add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (tail_nonneg m hx z))

private theorem power_near_one {u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hl : a ≤ 1) :
    |u ^ a - 1| ≤ |u - 1| ∧ u ^ a ≤ 1 + u := by
  rcases le_total u 1 with h | h
  · have h₁ := Real.self_le_rpow_of_le_one hu h hl
    have h₂ := Real.rpow_le_one hu h ha
    rw [abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> linarith
  have h₁ := Real.rpow_le_self_of_one_le h hl
  have h₂ := Real.one_le_rpow h ha
  rw [abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg (sub_nonneg.mpr h)]
  constructor <;> linarith

theorem ratio_nonneg (i j : Fin (m + 1)) (hm : 0 < m) (hx : 0 ≤ x)
    (hs : ∀ z, 0 ≤ s z) (γ : ℝ) (z : Circle) : 0 ≤ ratio i j γ x s z :=
  Real.rpow_nonneg (div_nonneg (hs z) ((base_pos i j hx z).le.trans (base_le i j hm hx z))) _

theorem ratio_cost (i j : Fin (m + 1)) (hm : 0 < m) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hs : ∀ z, 0 ≤ s z) (z : Circle) :
    base i j x z * |ratio i j γ x s z - 1| ≤ |s z - intensityAt i j x z| ∧
      base i j x z * ratio i j γ x s z ≤ base i j x z + s z := by
  have hp := base_pos i j hx z
  have hb := base_le i j hm hx z
  have ha := hp.trans_le hb
  have hu := div_nonneg (hs z) ha.le
  obtain ⟨hl,hr⟩ := power_near_one hu (sub_nonneg.mpr hg) (sub_le_self _ hγ)
  unfold ratio
  constructor
  · refine (mul_le_mul hb hl (abs_nonneg _) ha.le).trans_eq ?_
    rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]
  refine (mul_le_mul_of_nonneg_left hr hp.le).trans ?_
  rw [mul_add, mul_one]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hb hu).trans_eq (mul_div_cancel₀ _ ha.ne'))

theorem base_far (hm : 0 < m) (hx : 0 ≤ x) (hr : 0 < r)
    (hz : r ≤ dist z (signAt i j)) : base i j x z ≤ (r ^ 2)⁻¹ * tail m x z := by
  obtain ⟨ha,hc⟩ := profile_nonneg m hx z
  apply (base_le i j hm hx z).trans
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hr), mul_comm]
  have he := pow_le_pow_left₀ hr.le hz 2
  have hd := (base_pos i j hx z).le.trans (base_le i j hm hx z)
  refine (mul_le_mul_of_nonneg_left he hd).trans ?_
  unfold intensityAt signAt tail
  split
  · exact le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _))
  exact le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg _))

theorem error_far (hm : 0 < m) (hx : 0 ≤ x) (hr : 0 < r) (s : Circle → ℝ)
    (hz : r ≤ dist z (signAt i j)) : base i j x z ≤ error m x r s z := by
  unfold error
  exact (base_far hm hx hr hz).trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (tail_nonneg m hx z)).trans (le_add_of_nonneg_left
      (abs_nonneg _)))

private theorem other_tail (hx : 0 ≤ x) (hδ : δ ≤ 1)
    (hz : dist z (signAt i j) < δ) :
    |balancedPool m x z - intensityAt i j x z| ≤ tail m x z := by
  obtain ⟨ha,hc⟩ := profile_nonneg m hx z
  have h := cap_apart hδ hz
  rw [pool_sum, intensityAt, tail]
  split
  next he =>
    rw [signAt, ite_eq_left he] at h
    rw [add_sub_cancel_left, abs_of_nonneg hc]
    exact (le_mul_of_one_le_right hc (one_le_pow₀ h)).trans
      (le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg _)))
  next he =>
    rw [signAt, ite_eq_right he, neg_neg] at h
    rw [add_sub_cancel_right, abs_of_nonneg ha]
    exact (le_mul_of_one_le_right ha (one_le_pow₀ h)).trans
      (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _)))

theorem error_near (hm : 0 < m) (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hs : ∀ z, 0 ≤ s z) (hδ : δ ≤ 1) (hz : dist z (signAt i j) < δ) (r : ℝ) :
    base i j x z * |ratio i j γ x s z - 1| ≤ error m x r s z := by
  refine (ratio_cost i j hm hx hγ hg hs z).1.trans ?_
  refine (abs_sub_le _ (balancedPool m x z) _).trans (add_le_add le_rfl ?_)
  exact (other_tail hx hδ hz).trans (le_mul_of_one_le_left (tail_nonneg m hx z)
    (le_add_of_nonneg_right (by positivity)))

end Thermal.Stability.Rate.Leading.Belt
