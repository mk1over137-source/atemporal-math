/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapLimits

@[expose] public section

/-!
# Factors at a single coordinate of an exceptional count
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

variable {a : ℂ} {c γ : ℝ}

/-- Ratio of the wrong and assigned Poisson densities in the new frame. -/
def leakage (a : ℂ) (y : Circle) : ℝ :=
  poissonP a (move a y) / poissonP (-a) (move a y)

theorem leakage_pos (ha : ‖a‖ < 1) (y : Circle) : 0 < leakage a y :=
  div_pos (poissonP_pos ha _) (poissonP_pos (opposite ha) _)

theorem leakage_continuous (ha : ‖a‖ < 1) : Continuous (leakage a) :=
  ((poissonP_continuous ha).comp (move_continuous a)).div
    ((poissonP_continuous (opposite ha)).comp (move_continuous a))
    fun _ => (poissonP_pos (opposite ha) _).ne'

/-- Contribution of the ratio of true to assigned comparison intensity. -/
def correction (a : ℂ) (c γ : ℝ) (y : Circle) : ℝ :=
  (1 + c * leakage a y) ^ (1 - γ)

/-- Factor whose limit is the singular chord power. -/
def factor (a : ℂ) (c γ : ℝ) (y : Circle) : ℝ :=
  stretch a y ^ (2 * γ) * correction a c γ y

theorem correction_pos (ha : ‖a‖ < 1) (hc : 0 ≤ c) (γ : ℝ) (y : Circle) :
    0 < correction a c γ y :=
  rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc (leakage_pos ha y).le)) _

theorem factor_pos (ha : ‖a‖ < 1) (hc : 0 ≤ c) (γ : ℝ) (y : Circle) :
    0 < factor a c γ y :=
  mul_pos (rpow_pos_of_pos (stretch_pos ha y) _) (correction_pos ha hc γ y)

theorem correction_continuous (ha : ‖a‖ < 1) (hc : 0 ≤ c) (γ : ℝ) :
    Continuous (correction a c γ) := by
  unfold correction
  apply Continuous.rpow_const (continuous_const.add (continuous_const.mul (leakage_continuous ha)))
  exact fun y => Or.inl (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hc (leakage_pos ha y).le)).ne'

theorem factor_continuous (ha : ‖a‖ < 1) (hc : 0 ≤ c) (γ : ℝ) :
    Continuous (factor a c γ) :=
  ((stretch_continuous ha).rpow_const (fun z => Or.inl (stretch_pos ha z).ne')).mul
    (correction_continuous ha hc γ)

theorem leakage_eq (ha : ‖a‖ < 1) (y : Circle) :
    leakage a y = ((1 - ‖a‖) * adjust a * stretch a y) ^ 2 := density_ratio ha y

theorem leakage_power (ha : ‖a‖ < 1) (y : Circle) (γ : ℝ) :
    leakage a y ^ γ =
      (1 - ‖a‖) ^ (2 * γ) * adjust a ^ (2 * γ) * stretch a y ^ (2 * γ) := by
  have h := sub_pos.mpr ha
  have hu := adjust_pos a
  have hv := stretch_pos ha y
  rw [leakage_eq ha, ← Real.rpow_natCast_mul (mul_pos (mul_pos h hu) hv).le 2 γ,
    Nat.cast_ofNat, Real.mul_rpow (mul_pos h hu).le hv.le, Real.mul_rpow h.le hu.le]

section Limits

variable {a : ℕ → ℂ} {p y : Circle} {γ : ℕ → ℝ} {g : ℝ}

theorem leakage_tendsto (ha : Tendsto a atTop (𝓝 (conj (p : ℂ))))
    (hi : ∀ᶠ k in atTop, ‖a k‖ < 1) (hy : y ≠ p) :
    Tendsto (fun k => leakage (a k) y) atTop (𝓝 0) := by
  have h := (((ha.norm.const_sub 1).mul (adjust_tendsto ha)).mul (stretch_tendsto ha hi hy)).pow 2
  simp only [Complex.norm_conj, Circle.norm_coe, sub_self, zero_mul, zero_pow (by decide :
    (2 : ℕ) ≠ 0)] at h
  exact h.congr' (hi.mono fun k hk => (leakage_eq hk y).symm)

theorem correction_tendsto (ha : Tendsto a atTop (𝓝 (conj (p : ℂ))))
    (hi : ∀ᶠ k in atTop, ‖a k‖ < 1) (hy : y ≠ p) (c : ℝ)
    (hg : Tendsto γ atTop (𝓝 g)) :
    Tendsto (fun k => correction (a k) c (γ k) y) atTop (𝓝 1) := by
  have h := (((leakage_tendsto ha hi hy).const_mul c).const_add 1).rpow
    (hg.const_sub 1) (Or.inl (by simp))
  rw [mul_zero, add_zero, one_rpow] at h
  exact h

theorem factor_tendsto (ha : Tendsto a atTop (𝓝 (conj (p : ℂ))))
    (hi : ∀ᶠ k in atTop, ‖a k‖ < 1) (hy : y ≠ p) (c : ℝ)
    (hg : Tendsto γ atTop (𝓝 g)) :
    Tendsto (fun k => factor (a k) c (γ k) y) atTop (𝓝 (dist y p ^ (2 * -g))) := by
  have hd := dist_pos.mpr hy
  have h := ((stretch_tendsto ha hi hy).rpow (hg.const_mul 2)
    (Or.inl (inv_pos.mpr hd).ne')).mul (correction_tendsto ha hi hy c hg)
  rw [mul_one, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, ← mul_neg] at h
  exact h

end Limits

end Thermal.Stability.Rate.Leading.Cap
