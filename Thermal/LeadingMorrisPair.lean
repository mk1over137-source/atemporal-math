/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingMorrisPower
public import Thermal.SharpMarginal

@[expose] public section

/-!
# Root moments under the normalised circular ensemble

The pole may be any point of the circle. The exponent condition is strict
and is imposed before drawing an integrability conclusion.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal.Stability.Rate.Leading.Morris

variable {γ s : ℝ}

/-- A common rotation puts the pole at one, including at zero chord lengths. -/
theorem magnitude_power {n : ℕ} (p : Circle) (s : ℝ) (x : Fin n → Circle) :
    (∏ i, dist (p * x i) p ^ (2 * s)) = magnitude x ^ s := by
  rw [magnitude, ← Real.finsetProd_rpow _ _ (fun _ _ => sq_nonneg _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : dist (p * x i) p = dist (x i) 1 := by
    change dist (↑(p * x i) : ℂ) (p : ℂ) = dist (x i : ℂ) ((1 : Circle) : ℂ)
    rw [Complex.dist_eq, Complex.dist_eq, Circle.coe_mul, Circle.coe_one,
      show (p : ℂ) * x i - p = p * ((x i : ℂ) - 1) by ring, norm_mul, Circle.norm_coe, one_mul]
  rw [h]
  simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul (dist_nonneg (x := x i) (y := 1)) 2 s

/-- The root moment with exponent 2s in angular units. -/
def moment (ν : Measure Circle) (n : ℕ) (γ s : ℝ) (p : Circle) : ℝ :=
  ∫ x, Sharp.P n γ x * ∏ i, dist (x i) p ^ (2 * s) ∂Measure.pi (fun _ => ν)

variable (ν : Measure Circle) [ν.IsHaarMeasure]

private theorem moment_power (n : ℕ) (γ s : ℝ) (p : Circle) :
    moment ν n γ s p =
      exp (-angleCost n γ) / ((2 * π) ^ (1 - γ)) ^ n * power ν n γ s := by
  unfold moment power
  rw [← integral_mul_left_eq_self _ (fun _ : Fin n => p), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Sharp.P, Weighted.chordProduct_rotate, mul_assoc]
  exact congrArg (_ * ·) (congrArg (_ * ·) (magnitude_power p s x))

/-- Nonintegrable real functions have integral zero. Strict positivity of the
computed Mellin transform thus yields integrability without a majorant. -/
theorem moment_integrable (hγ : 0 < γ) (n : ℕ) (hs : -(1 / 2) < s) (p : Circle) :
    Integrable (fun x => Sharp.P n γ x * ∏ i, dist (x i) p ^ (2 * s))
      (Measure.pi (fun _ => ν)) := by
  have hp : 0 < moment ν n γ s p := by
    rw [moment_power]
    exact mul_pos (by positivity) (power_pos ν hγ n hs)
  exact of_not_not fun h => hp.ne' (integral_undef h)

/-- The full product formula in the normalisation used for the cap integrals. -/
theorem moment_formula (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (n : ℕ)
    (hs : -(1 / 2) < s) (p : Circle) :
    moment ν n γ s p = ∏ j ∈ Finset.range n, ratio (1 + γ * j) s := by
  have h := Sharp.P_mass ν hν n hγ.le
  rw [moment_power, power_ratio ν hγ n hs, ← mul_assoc]
  unfold Sharp.P at h
  rw [integral_const_mul] at h
  simp only [power, Real.rpow_zero, mul_one, h, one_mul]

end Thermal.Stability.Rate.Leading.Morris
