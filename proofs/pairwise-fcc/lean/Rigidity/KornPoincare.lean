/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.KornHarmonicCube
import Sobolev.WeightedPoincareVector

/-!
# Weighted Poincaré for the gradient of a smooth map

`∫_Ω |Dw - A|² ≤ C ∫_Ω dist(x, Ωᶜ)² |D²w|²` on a connected `(L,R)`-Lipschitz set, from
`Sobolev.weighted_poincare_vector` applied to `Dw` (viewed in `ℝ^{n×n}`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace Rigidity.KornProof

open Rigidity.BabyKorn

variable {d : ℕ}

/-- For open `Ω`, the distance to `frontier Ω` is at most the distance to `Ωᶜ`. -/
lemma infDist_frontier_le_compl {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) {y : E d}
    (hy : y ∈ Ω) : infDist y (frontier Ω) ≤ infDist y Ωᶜ := by
  refine (le_infDist hne).2 fun z hz => ?_
  have hS : IsPreconnected (segment ℝ y z) := (convex_segment y z).isPreconnected
  obtain ⟨x, hxS, hxf⟩ : (segment ℝ y z ∩ frontier Ω).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hsub : segment ℝ y z ⊆ Ω ∪ (closure Ω)ᶜ := by
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · exact Or.inl hxΩ
      · refine Or.inr fun hxc => ?_
        have : x ∈ frontier Ω := ⟨hxc, by rwa [hΩ.interior_eq]⟩
        exact (eq_empty_iff_forall_notMem.1 h) x ⟨hx, this⟩
    have hzc : z ∈ (closure Ω)ᶜ := by
      intro hzc
      exact (eq_empty_iff_forall_notMem.1 h) z
        ⟨right_mem_segment ℝ y z, ⟨hzc, by rwa [hΩ.interior_eq]⟩⟩
    obtain ⟨x, -, hx1, hx2⟩ := hS Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl hsub
      ⟨y, left_mem_segment ℝ y z, hy⟩ ⟨z, right_mem_segment ℝ y z, hzc⟩
    exact hx2 (subset_closure hx1)
  exact (infDist_le_dist_of_mem hxf).trans (by
    simpa [dist_comm] using segment_subset_closedBall_left y z hxS)

/-- A Lipschitz set is bounded, hence not all of `E d`. -/
lemma compl_nonempty [NeZero d] {L : ℝ≥0} {R : ℝ} {Ω : Set (E d)}
    (hΩ : Sobolev.IsLipschitzSet L R Ω) : Ωᶜ.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
  exact NormedSpace.unbounded_univ ℝ (E d) (h ▸ hΩ.isBounded)

/-- The gradient `y ↦ (∂ᵢ wⱼ y)_{ij}` as a map to `ℝ^{d×d}`. -/
def gradVec (w : E d → E d) (y : E d) : EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p => pd p.1 (fun x => w x p.2) y

lemma enorm_gradVec_sub_rpow (w : E d → E d) (y : E d)
    (a : EuclideanSpace ℝ (Fin d × Fin d)) :
    ‖gradVec w y - a‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∑ i, ∑ j, (pd i (fun x => w x j) y - a (i, j)) ^ 2) := by
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), ← Finset.univ_product_univ,
    Finset.sum_product]
  simp [gradVec, Real.norm_eq_abs, sq_abs]

lemma gradVec_contDiffOn {Ω : Set (E d)} (hΩ : IsOpen Ω) {w : E d → E d}
    (hw : ∀ k, ContDiffOn ℝ ∞ (fun y => w y k) Ω) : ContDiffOn ℝ 1 (gradVec w) Ω := by
  refine (contDiffOn_piLp' 2) fun p => ?_
  have h := ((hw p.2).fderiv_of_isOpen hΩ (m := 1) (by simp))
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p.1 1)).contDiff.comp_contDiffOn
    h)

lemma norm_fderiv_gradVec_sq_le {Ω : Set (E d)} (hΩ : IsOpen Ω) {w : E d → E d}
    (hw : ∀ k, ContDiffOn ℝ ∞ (fun y => w y k) Ω) {y : E d} (hy : y ∈ Ω) :
    ‖fderiv ℝ (gradVec w) y‖ ^ 2 ≤ d * hessSq w y := by
  set D := fderiv ℝ (gradVec w) y
  have hD : HasFDerivAt (gradVec w) D y :=
    (((gradVec_contDiffOn hΩ hw).differentiableOn one_ne_zero y hy).differentiableAt
      (hΩ.mem_nhds hy)).hasFDerivAt
  have hcomp : ∀ (v : E d) (p : Fin d × Fin d),
      |D v p| ≤ ‖fderiv ℝ (fderiv ℝ (fun x => w x p.2)) y‖ * ‖v‖ := by
    intro v p
    let π : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ := EuclideanSpace.proj p
    let ev : (E d →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p.1 (1 : ℝ))
    have h2 : ContDiffOn ℝ 1 (fderiv ℝ (fun x => w x p.2)) Ω :=
      (hw p.2).fderiv_of_isOpen hΩ (by simp)
    have hd2 : HasFDerivAt (fderiv ℝ (fun x => w x p.2))
        (fderiv ℝ (fderiv ℝ (fun x => w x p.2)) y) y :=
      ((h2.differentiableOn one_ne_zero y hy).differentiableAt (hΩ.mem_nhds hy)).hasFDerivAt
    have e1 : HasFDerivAt (fun x => gradVec w x p) (π.comp D) y := π.hasFDerivAt.comp y hD
    have e2 : HasFDerivAt (fun x => gradVec w x p)
        (ev.comp (fderiv ℝ (fderiv ℝ (fun x => w x p.2)) y)) y := ev.hasFDerivAt.comp y hd2
    have := congrArg (fun T : E d →L[ℝ] ℝ => T v) (e1.unique e2)
    simp only [ContinuousLinearMap.comp_apply] at this
    change D v p = _ at this
    rw [this, ← Real.norm_eq_abs]
    simp only [ev, ContinuousLinearMap.apply_apply]
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ (fun x => w x p.2)) y v‖ *
          ‖EuclideanSpace.single p.1 (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ (fun x => w x p.2)) y‖ * ‖v‖ * 1 := by
          gcongr
          · exact ContinuousLinearMap.le_opNorm _ _
          · simp
      _ = _ := mul_one _
  have hbound : ‖D‖ ≤ Real.sqrt (d * hessSq w y) := by
    refine D.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by
      have := hessSq_nonneg w y; positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ p, ‖D v p‖ ^ 2
        ≤ ∑ p : Fin d × Fin d, (‖fderiv ℝ (fderiv ℝ (fun x => w x p.2)) y‖ * ‖v‖) ^ 2 := by
          gcongr with p
          rw [Real.norm_eq_abs]
          exact hcomp v p
      _ = d * hessSq w y * ‖v‖ ^ 2 := by
          rw [← Finset.univ_product_univ, Finset.sum_product]
          simp [hessSq, mul_pow, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  calc ‖D‖ ^ 2 ≤ Real.sqrt (d * hessSq w y) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (by have := hessSq_nonneg w y; positivity)

/-- Weighted Poincaré applied to the gradient of a smooth map. -/
theorem lintegral_grad_sub_le [NeZero d] (L : ℝ≥0) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Ω : Set (E d)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ w : E d → E d, (∀ k, ContDiffOn ℝ ∞ (fun y => w y k) Ω) →
        ∃ A : Fin d → Fin d → ℝ,
          ∫⁻ y in Ω, ENNReal.ofReal (∑ i, ∑ j, (pd i (fun x => w x j) y - A i j) ^ 2) ≤
            C * ∫⁻ y in Ω, ENNReal.ofReal (infDist y Ωᶜ) ^ 2 * ENNReal.ofReal (hessSq w y) := by
  set C₀ : ℝ≥0∞ := (Fintype.card (Fin d × Fin d) : ℝ≥0∞) ^ (2 : ℝ) *
    Sobolev.weightedPoincareConst d 2 (max L 1) R
  have hC₀ : C₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.natCast_ne_top _)) (Sobolev.weightedPoincareConst_ne_top (by norm_num))
  refine ⟨C₀ * d, ENNReal.mul_ne_top hC₀ (ENNReal.natCast_ne_top _), fun Ω hΩ hconn w hw => ?_⟩
  obtain ⟨a, ha⟩ := Sobolev.weighted_poincare_vector hΩ hconn (by norm_num : (1 : ℝ) ≤ 2)
    (gradVec_contDiffOn hΩ.isOpen hw)
  refine ⟨fun i j => a (i, j), ?_⟩
  simp_rw [← enorm_gradVec_sub_rpow]
  refine ha.trans ?_
  rw [mul_assoc C₀, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine mul_le_mul' le_rfl (setLIntegral_mono' hΩ.isOpen.measurableSet fun y hy => ?_)
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_left_comm]
  gcongr
  · exact infDist_frontier_le_compl hΩ.isOpen (compl_nonempty hΩ) hy
  · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_fderiv_gradVec_sq_le hΩ.isOpen hw hy)

end Rigidity.KornProof
