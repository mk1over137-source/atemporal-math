/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicSmooth

/-!
# `L^p` sup bounds for harmonic functions on cubes

* `setIntegral_rpow_le`: Jensen/Hölder, `(∫_s f)^p ≤ |s|^(p-1) ∫_s f^p`;
* `integrableOn_of_integrableOn_rpow`: `L^p ⊆ L¹` on a set of finite measure;
* `abs_rpow_le_of_harmonic`: `|w(y)|^p ≤ C ∫_{cube} |w|^p` for harmonic `w` (`p ≥ 1`).

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Rigidity
namespace Harmonic

open Rigidity.Mollifier

variable {n : ℕ}

theorem setIntegral_rpow_le {s : Set (E n)} (hs : MeasurableSet s) (h0 : volume s ≠ 0)
    (htop : volume s ≠ ⊤) {f : E n → ℝ} {p : ℝ} (hp : 1 ≤ p) (hf0 : ∀ x ∈ s, 0 ≤ f x)
    (hf : IntegrableOn f s) (hfp : IntegrableOn (fun x => f x ^ p) s) :
    (∫ x in s, f x) ^ p ≤ (volume s).toReal ^ (p - 1) * ∫ x in s, f x ^ p := by
  have hJ := (convexOn_rpow hp).map_set_average_le (μ := volume) (t := s) (f := f)
    (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)) isClosed_Ici h0 htop
    (by
      rw [ae_restrict_iff' hs]
      exact Eventually.of_forall hf0) hf hfp
  simp only [setAverage_eq, smul_eq_mul, Measure.real] at hJ
  set V := (volume s).toReal with hV
  have hVpos : 0 < V := ENNReal.toReal_pos h0 htop
  set I := ∫ x in s, f x
  set J := ∫ x in s, f x ^ p
  have hI : 0 ≤ I := setIntegral_nonneg hs hf0
  have h1 : (V⁻¹ * I) ^ p = V⁻¹ ^ p * I ^ p := Real.mul_rpow (by positivity) hI
  have h2 : V⁻¹ ^ p = V⁻¹ ^ (p - 1) * V⁻¹ := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one]; field_simp
  have h3 : V⁻¹ ^ (p - 1) = (V ^ (p - 1))⁻¹ := Real.inv_rpow hVpos.le _
  have hVp : 0 < V ^ (p - 1) := Real.rpow_pos_of_pos hVpos _
  rw [h1, h2, h3] at hJ
  have : (V ^ (p - 1))⁻¹ * V⁻¹ * I ^ p ≤ V⁻¹ * J := hJ
  have h4 : I ^ p ≤ V ^ (p - 1) * J := by
    have := mul_le_mul_of_nonneg_left this (mul_pos hVp hVpos).le
    have e1 : V ^ (p - 1) * V * ((V ^ (p - 1))⁻¹ * V⁻¹ * I ^ p) = I ^ p := by
      field_simp
    have e2 : V ^ (p - 1) * V * (V⁻¹ * J) = V ^ (p - 1) * J := by field_simp
    linarith
  exact h4

theorem integrableOn_of_integrableOn_rpow {s : Set (E n)}
    (htop : volume s ≠ ⊤) {f : E n → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hm : AEStronglyMeasurable f (volume.restrict s))
    (hfp : IntegrableOn (fun x => |f x| ^ p) s) : IntegrableOn f s := by
  have hc : IntegrableOn (fun _ : E n => (1 : ℝ)) s := by
    exact integrableOn_const htop
  refine Integrable.mono' (hc.add hfp) hm (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  by_cases h : |f x| ≤ 1
  · have : 0 ≤ |f x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    linarith
  · push Not at h
    have : |f x| ^ (1 : ℝ) ≤ |f x| ^ p := Real.rpow_le_rpow_of_exponent_le h.le hp
    rw [Real.rpow_one] at this
    linarith

/-- `L^p` sup bound for harmonic functions on a cube. -/
theorem abs_rpow_le_of_harmonic [NeZero n] {w : E n → ℝ} {x₀ : E n} {r : ℝ} (hr : 0 < r)
    (hw : InnerProductSpace.HarmonicOnNhd w (cube x₀ r)) {p : ℝ} (hp : 1 ≤ p)
    (hint : IntegrableOn (fun x => |w x| ^ p) (cube x₀ r)) {y : E n}
    (hy : y ∈ cube x₀ (r / 2)) :
    |w y| ^ p ≤ (fbSup / ((r / 4) ^ n * bumpMass n)) ^ p * (2 * r) ^ (n * (p - 1)) *
      ∫ x in cube x₀ r, |w x| ^ p := by
  have hm : AEStronglyMeasurable w (volume.restrict (cube x₀ r)) :=
    hw.continuousOn.aestronglyMeasurable (isOpen_cube x₀ r).measurableSet
  have hint1 : IntegrableOn w (cube x₀ r) :=
    integrableOn_of_integrableOn_rpow
      (by rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hp hm hint
  have h1 := abs_le_integral_of_harmonic hr hw hint1 hy
  have hZ := bumpMass_pos (n := n)
  have hK : 0 ≤ fbSup / ((r / 4) ^ n * bumpMass n) := by
    have := fbSup_nonneg; positivity
  have hI : 0 ≤ ∫ x in cube x₀ r, |w x| := setIntegral_nonneg (isOpen_cube x₀ r).measurableSet
    fun _ _ => abs_nonneg _
  have hvol : (volume (cube x₀ r)).toReal = (2 * r) ^ n := volume_cube_toReal x₀ hr.le
  have h2 := setIntegral_rpow_le (isOpen_cube x₀ r).measurableSet
    (by rw [volume_cube]; exact (ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by linarith)) n).ne')
    (by rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hp
    (f := fun x => |w x|) (fun _ _ => abs_nonneg _) hint1.abs hint
  rw [hvol, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h2
  calc |w y| ^ p ≤ ((fbSup / ((r / 4) ^ n * bumpMass n)) * ∫ x in cube x₀ r, |w x|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    _ = (fbSup / ((r / 4) ^ n * bumpMass n)) ^ p * (∫ x in cube x₀ r, |w x|) ^ p :=
        Real.mul_rpow hK hI
    _ ≤ (fbSup / ((r / 4) ^ n * bumpMass n)) ^ p *
          ((2 * r) ^ ((n : ℝ) * (p - 1)) * ∫ x in cube x₀ r, |w x| ^ p) := by
        gcongr
    _ = _ := by ring

end Harmonic
end Rigidity
