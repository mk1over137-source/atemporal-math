/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicHessian
import Rigidity.HarmonicLp

/-!
# Harmonic matrix fields

Matrix-valued maps `Φ : ℝⁿ → (ℝⁿ →L ℝⁿ)` with harmonic entries `Φ x eⱼ i` (`HarmMat`), the
derivative `Dw` of a map with harmonic components is of this type, and a sup bound
`fnorm (Φ y) ≤ C ∫_{cube} fnorm Φ`.  Also gradient-to-oscillation lemmas on convex sets.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Rigidity
namespace Harmonic

open Rigidity.Mollifier Rigidity.BabyKorn

variable {n : ℕ}

/-- `e j`, the `j`-th standard basis vector. -/
abbrev e (j : Fin n) : E n := EuclideanSpace.single j 1

/-- All entries of the matrix field `Φ` are harmonic on `s`. -/
def HarmMat (Φ : E n → (E n →L[ℝ] E n)) (s : Set (E n)) : Prop :=
  ∀ i j, InnerProductSpace.HarmonicOnNhd (fun x => Φ x (e j) i) s

lemma fnorm_le_sum_abs (A : E n →L[ℝ] E n) : fnorm A ≤ ∑ i, ∑ j, |A (e j) i| := by
  have h0 : 0 ≤ ∑ i, ∑ j, |A (e j) i| := by positivity
  refine (sq_le_sq₀ (fnorm_nonneg A) h0).1 ?_
  rw [fnorm_sq_eq_sum_apply]
  calc ∑ i, ∑ j, (A (e j) i) ^ 2 ≤ ∑ i, (∑ j, |A (e j) i|) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun j => |A (e j) i|) fun j _ => abs_nonneg _
        simpa [sq_abs] using this
    _ ≤ (∑ i, ∑ j, |A (e j) i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => ∑ j, |A (e j) i|)
          fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _

section Deriv

variable {w : E n → E n} {U : Set (E n)}

lemma differentiableAt_of_comp (hU : IsOpen U)
    (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U) {x : E n} (hx : x ∈ U) :
    DifferentiableAt ℝ w x :=
  differentiableAt_euclidean.2 fun i =>
    ((contDiffOn_of_harmonic hU (hw i)) x hx |>.contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)

lemma fderiv_apply_eq_pd {x : E n} (hd : DifferentiableAt ℝ w x) (i j : Fin n) :
    fderiv ℝ w x (e j) i = pd j (comp w i) x := by
  have h1 : HasFDerivAt (comp w i) ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).comp (fderiv ℝ w x)) x :=
    (EuclideanSpace.proj i : E n →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt
  unfold pd
  rw [h1.fderiv]
  rfl

lemma Ssq_eq_fnorm_sq {x : E n} (hd : DifferentiableAt ℝ w x) :
    Ssq w x = fnorm (fderiv ℝ w x) ^ 2 := by
  rw [fnorm_sq_eq_sum_apply]
  unfold Ssq
  simp_rw [fderiv_apply_eq_pd hd]

lemma harmMat_fderiv (hU : IsOpen U) (hw : ∀ i, InnerProductSpace.HarmonicOnNhd (comp w i) U) :
    HarmMat (fderiv ℝ w) U := by
  intro i j x hx
  have := harmonicOnNhd_pd hU (hw i) j x hx
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 this
  filter_upwards [hU.mem_nhds hx] with y hy
  exact fderiv_apply_eq_pd (differentiableAt_of_comp hU hw hy) i j

end Deriv

/-- **Sup bound for harmonic matrix fields** from the `L¹` norm of `fnorm Φ` on a cube. -/
theorem fnorm_le_integral [NeZero n] {Φ : E n → (E n →L[ℝ] E n)} {y : E n} {r : ℝ} (hr : 0 < r)
    (hΦ : HarmMat Φ (cube y r)) (hint : IntegrableOn (fun x => fnorm (Φ x)) (cube y r)) :
    fnorm (Φ y) ≤ n ^ 2 * (fbSup / ((r / 4) ^ n * bumpMass n)) *
      ∫ x in cube y r, fnorm (Φ x) := by
  have hK : 0 ≤ fbSup / ((r / 4) ^ n * bumpMass n) := by
    have := bumpMass_pos (n := n); have := fbSup_nonneg; positivity
  have hy : y ∈ cube y (r / 2) := fun i => by
    simp only [sub_self, abs_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]; positivity
  have hent : ∀ i j, |Φ y (e j) i| ≤ fbSup / ((r / 4) ^ n * bumpMass n) *
      ∫ x in cube y r, fnorm (Φ x) := by
    intro i j
    have hm : AEStronglyMeasurable (fun x => Φ x (e j) i) (volume.restrict (cube y r)) :=
      (hΦ i j).continuousOn.aestronglyMeasurable (isOpen_cube y r).measurableSet
    have hi : IntegrableOn (fun x => Φ x (e j) i) (cube y r) :=
      Integrable.mono' hint hm (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using abs_apply_le_fnorm (Φ x) i j)
    refine (abs_le_integral_of_harmonic hr (hΦ i j) hi hy).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK
    refine setIntegral_mono_on hi.abs hint (isOpen_cube y r).measurableSet fun x _ => ?_
    exact abs_apply_le_fnorm (Φ x) i j
  refine (fnorm_le_sum_abs _).trans ?_
  calc ∑ i, ∑ j, |Φ y (e j) i| ≤ ∑ _i : Fin n, ∑ _j : Fin n, fbSup / ((r / 4) ^ n * bumpMass n) *
        ∫ x in cube y r, fnorm (Φ x) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
    _ = _ := by simp; ring

end Harmonic
end Rigidity
