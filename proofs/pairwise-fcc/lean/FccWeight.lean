module

public import FccSpec

/-! A squared-distance test for uniqueness of weights.  Assign weight one half to
ordinary vertices and zero to auxiliary centres.  The diagonal of the reduced
squared-distance matrix vanishes only at centres. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Fcc

/-- Squared distance minus the two prescribed vertex weights. -/
def reducedDist (h : Point → ℝ) (x y : Point) : ℝ :=
  dist x y ^ 2 - h x - h y

private theorem reducedRow (h c : Point → ℝ) (S : Finset Point)
    (hs : ∑ x ∈ S, c x = 0) (hm : ∑ x ∈ S, c x • x = 0) (y : Point) :
    ∑ x ∈ S, c x * reducedDist h x y = ∑ x ∈ S, c x * (‖x‖ ^ 2 - h x) := by
  have he (x : Point) : c x * reducedDist h x y =
      c x * (‖x‖ ^ 2 - h x) + c x * (‖y‖ ^ 2 - h y) - 2 * inner ℝ (c x • x) y := by
    rw [reducedDist, dist_eq_norm, norm_sub_sq_real, real_inner_smul_left]
    ring
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hs, ← mul_sum, ← sum_inner, hm]
  simp

private theorem reducedZero (h c : Point → ℝ) (S : Finset Point)
    (hs : ∑ x ∈ S, c x = 0) (hm : ∑ x ∈ S, c x • x = 0)
    (hd : ∀ y ∈ S, ∀ x ∈ S, c y * (c x * reducedDist h x y) ≤ 0) :
    ∀ y ∈ S, ∀ x ∈ S, c y * (c x * reducedDist h x y) = 0 := by
  have hz : ∑ y ∈ S, ∑ x ∈ S, c y * (c x * reducedDist h x y) = 0 := by
    simp_rw [← mul_sum, reducedRow h c S hs hm]
    rw [← sum_mul, hs, zero_mul]
  have hz' := (sum_eq_zero_iff_of_nonpos (fun y hy => sum_nonpos (hd y hy))).mp hz
  exact fun y hy => (sum_eq_zero_iff_of_nonpos (hd y hy)).mp (hz' y hy)

/-- A dependence with zero total mass and first moment and nonpositive pair
terms is trivial. The diagonal forces the surviving vertex weights to vanish.
Two distinct surviving points would then have zero distance. -/
theorem reducedUnique (h c : Point → ℝ) (S : Finset Point)
    (hs : ∑ x ∈ S, c x = 0) (hm : ∑ x ∈ S, c x • x = 0)
    (hd : ∀ y ∈ S, ∀ x ∈ S, c y * (c x * reducedDist h x y) ≤ 0) :
    ∀ x ∈ S, c x = 0 := by
  have hz := reducedZero h c S hs hm hd
  have he (x : Point) (hx : x ∈ S) (hc : c x ≠ 0)
      (y : Point) (hy : y ∈ S) (hc' : c y ≠ 0) : reducedDist h x y = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (hz y hy x hx)).resolve_left hc')).resolve_left hc
  have hh (x : Point) (hx : x ∈ S) (hc : c x ≠ 0) : h x = 0 := by
    have eq := he x hx hc x hx hc
    rw [reducedDist, dist_self] at eq
    linarith
  intro x hx
  by_contra hc
  have other (y : Point) (hy : y ∈ S) (hne : y ≠ x) : c y = 0 := by
    by_contra hc'
    have eq := he y hy hc' x hx hc
    rw [reducedDist, hh x hx hc, hh y hy hc', sub_zero, sub_zero] at eq
    exact (pow_ne_zero 2 (dist_ne_zero.mpr hne)) eq
  exact hc ((sum_eq_single_of_mem x hx other).symm.trans hs)

end Fcc
