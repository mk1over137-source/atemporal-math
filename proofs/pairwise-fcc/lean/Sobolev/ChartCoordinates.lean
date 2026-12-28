/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib
import Sobolev.PoincareBox

/-!
# Chart coordinates

Transport lemmas for the boundary Poincare inequality (Lemma 5.7): a rotation `Φ` with
`Φ ν = e_last`, the affine isometry `chartMap x Φ z = x + Φ⁻¹ z`, and the Fubini splitting
of `E (m+1)` along the last coordinate.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance
of the author.
-/

noncomputable section

open MeasureTheory Metric Set Function
open scoped ENNReal

namespace Sobolev

section split

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- The point with last coordinate `t` and first `m` coordinates `x'`. -/
def pt (t : ℝ) (x' : Fin m → ℝ) : E := WithLp.toLp 2 (Fin.insertNth (Fin.last m) t x')

/-- The first `m` coordinates. -/
def init' (z : E) : Fin m → ℝ := fun i => z (Fin.castSucc i)

/-- The last basis vector. -/
def lastVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1

@[simp] lemma pt_last (t : ℝ) (x' : Fin m → ℝ) : pt t x' (Fin.last m) = t := by
  simp [pt]

@[simp] lemma pt_castSucc (t : ℝ) (x' : Fin m → ℝ) (i : Fin m) :
    pt t x' (Fin.castSucc i) = x' i := by
  have : Fin.castSucc i = (Fin.last m).succAbove i := (Fin.succAbove_last_apply i).symm
  rw [this]; simp [pt]

@[simp] lemma init'_pt (t : ℝ) (x' : Fin m → ℝ) : init' (pt t x') = x' := by
  ext i; simp [init']

lemma pt_init' (z : E) : pt (z (Fin.last m)) (init' z) = z := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [init']

lemma lastVec_apply_last : lastVec m (Fin.last m) = 1 := by simp [lastVec]

lemma lastVec_apply_castSucc (i : Fin m) : lastVec m (Fin.castSucc i) = 0 := by
  simp [lastVec, (Fin.castSucc_lt_last i).ne]

lemma norm_lastVec : ‖lastVec m‖ = 1 := by simp [lastVec]

lemma pt_eq (t : ℝ) (x' : Fin m → ℝ) : pt t x' = pt 0 x' + t • lastVec m := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [lastVec_apply_last]
  · simp [lastVec_apply_castSucc]

lemma pt_add_smul_lastVec (z : E) (s : ℝ) :
    z + s • lastVec m = pt (z (Fin.last m) + s) (init' z) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [lastVec_apply_last]
  · simp [lastVec_apply_castSucc, init']

/-- The measurable equivalence splitting off the last coordinate. -/
def splitEquiv : E ≃ᵐ ℝ × (Fin m → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last m))

lemma splitEquiv_symm_apply (q : ℝ × (Fin m → ℝ)) : (splitEquiv (m := m)).symm q = pt q.1 q.2 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [splitEquiv, pt]
  · have : Fin.castSucc j = (Fin.last m).succAbove j := (Fin.succAbove_last_apply j).symm
    rw [this]; simp [splitEquiv, pt]

lemma splitEquiv_measurePreserving :
    MeasurePreserving (splitEquiv (m := m)) volume (volume : Measure (ℝ × (Fin m → ℝ))) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)) |>.symm).symm.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m))

lemma measurable_pt_uncurry : Measurable (fun q : ℝ × (Fin m → ℝ) => pt q.1 q.2) := by
  have : (fun q : ℝ × (Fin m → ℝ) => pt q.1 q.2) = (splitEquiv (m := m)).symm :=
    funext fun q => (splitEquiv_symm_apply q).symm
  rw [this]; exact (splitEquiv (m := m)).symm.measurable

/-- Fubini/Tonelli splitting of the last coordinate, `x'` outside and `t` inside. -/
lemma lintegral_split {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z = ∫⁻ x' : Fin m → ℝ, ∫⁻ t : ℝ, g (pt t x') := by
  have h1 := (splitEquiv_measurePreserving (m := m)).symm.lintegral_comp_emb
    (splitEquiv (m := m)).symm.measurableEmbedding g
  simp only [splitEquiv_symm_apply] at h1
  rw [← h1, Measure.volume_eq_prod _ _]
  exact lintegral_prod_symm' (fun q : ℝ × (Fin m → ℝ) => g (pt q.1 q.2))
    (hg.comp measurable_pt_uncurry)

lemma lintegral_split_le (g : E → ℝ≥0∞) :
    ∫⁻ z, g z ≤ ∫⁻ x' : Fin m → ℝ, ∫⁻ t : ℝ, g (pt t x') := by
  have h1 := (splitEquiv_measurePreserving (m := m)).symm.lintegral_comp_emb
    (splitEquiv (m := m)).symm.measurableEmbedding g
  simp only [splitEquiv_symm_apply] at h1
  rw [← h1, Measure.volume_eq_prod _ _]
  calc _ = ∫⁻ q : (Fin m → ℝ) × ℝ, g (pt q.2 q.1) := by
        rw [← lintegral_prod_swap (fun q : ℝ × (Fin m → ℝ) => g (pt q.1 q.2))]
        rfl
    _ ≤ _ := lintegral_prod_le (fun q : (Fin m → ℝ) × ℝ => g (pt q.2 q.1))

lemma measurable_lintegral_pt {g : E → ℝ≥0∞} (hg : Measurable g) (ν : Measure ℝ) [SFinite ν] :
    Measurable (fun x' : Fin m → ℝ => ∫⁻ t, g (pt t x') ∂ν) := by
  have := Measurable.lintegral_prod_right' (ν := ν)
    (f := fun q : (Fin m → ℝ) × ℝ => g (pt q.2 q.1))
    (hg.comp (measurable_pt_uncurry.comp measurable_swap))
  exact this

/-- Slice description of a set. -/
lemma lintegral_slice_le {S : Set E} (hS : MeasurableSet S) (A : Set (Fin m → ℝ))
    (G : (Fin m → ℝ) → Set ℝ) (hG : ∀ x', MeasurableSet (G x')) (hA : MeasurableSet A)
    (hSG : ∀ x' t, pt t x' ∈ S ↔ x' ∈ A ∧ t ∈ G x') (g : E → ℝ≥0∞) :
    ∫⁻ z in S, g z ≤ ∫⁻ x' in A, ∫⁻ t in G x', g (pt t x') := by
  rw [← lintegral_indicator hS]
  refine (lintegral_split_le _).trans ?_
  rw [← lintegral_indicator hA]
  refine le_of_eq (lintegral_congr fun x' => ?_)
  by_cases hx : x' ∈ A
  · rw [indicator_of_mem hx, ← lintegral_indicator (hG x')]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ G x'
    · rw [indicator_of_mem ht, indicator_of_mem ((hSG x' t).2 ⟨hx, ht⟩)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht ((hSG x' t).1 h).2)]
  · rw [indicator_of_notMem hx]
    simp only [indicator_of_notMem (fun h => hx ((hSG x' _).1 h).1), lintegral_zero]

lemma lintegral_slice_eq {S : Set E} (hS : MeasurableSet S) (A : Set (Fin m → ℝ))
    (G : (Fin m → ℝ) → Set ℝ) (hG : ∀ x', MeasurableSet (G x')) (hA : MeasurableSet A)
    (hSG : ∀ x' t, pt t x' ∈ S ↔ x' ∈ A ∧ t ∈ G x') {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in S, g z = ∫⁻ x' in A, ∫⁻ t in G x', g (pt t x') := by
  rw [← lintegral_indicator hS, lintegral_split (hg.indicator hS), ← lintegral_indicator hA]
  refine lintegral_congr fun x' => ?_
  by_cases hx : x' ∈ A
  · rw [indicator_of_mem hx, ← lintegral_indicator (hG x')]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ G x'
    · rw [indicator_of_mem ht, indicator_of_mem ((hSG x' t).2 ⟨hx, ht⟩)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht ((hSG x' t).1 h).2)]
  · rw [indicator_of_notMem hx]
    simp only [indicator_of_notMem (fun h => hx ((hSG x' _).1 h).1), lintegral_zero]

end split

section rot

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- Every unit vector `ν` is mapped to the last basis vector by a linear isometry equivalence
(a reflection). -/
theorem exists_rot_to_last {ν : E} (hν : ‖ν‖ = 1) : ∃ Φ : E ≃ₗᵢ[ℝ] E, Φ ν = lastVec m :=
  ⟨Submodule.reflection (ℝ ∙ (ν - lastVec m))ᗮ, Submodule.reflection_sub (by rw [hν, norm_lastVec])⟩

/-- Graph coordinates: `z ↦ x + Φ⁻¹ z`; an affine isometry of `E`. -/
def chartMap (x : EuclideanSpace ℝ (Fin (m + 1)))
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (z : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) := x + Φ.symm z


variable {x ν : EuclideanSpace ℝ (Fin (m + 1))}
  {Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))}

lemma dist_chartMap (z : E) : dist (chartMap x Φ z) x = ‖z‖ := by
  simp [chartMap, dist_eq_norm]

lemma inner_chartMap (hΦ : Φ ν = lastVec m) (z : E) :
    inner ℝ ν (chartMap x Φ z) = inner ℝ ν x + z (Fin.last m) := by
  have h1 : inner ℝ ν (Φ.symm z) = inner ℝ (lastVec m) z := by
    rw [← hΦ, ← Φ.inner_map_map (x := ν) (y := Φ.symm z)]; simp [hΦ]
  rw [chartMap, inner_add_right, h1]
  simp [lastVec, EuclideanSpace.inner_single_left]

lemma chartMap_add_smul (hΦ : Φ ν = lastVec m) (z : E) (s : ℝ) :
    chartMap x Φ (z + s • lastVec m) = chartMap x Φ z + s • ν := by
  have : Φ.symm (lastVec m) = ν := by rw [← hΦ]; simp
  simp [chartMap, this, add_assoc]

lemma chartMap_eq_comp (x : E) (Φ : E ≃ₗᵢ[ℝ] E) :
    chartMap x Φ = (fun y => x + y) ∘ Φ.symm := rfl

lemma chartMap_measurePreserving (x : E) (Φ : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (chartMap x Φ) volume volume := by
  rw [chartMap_eq_comp]
  exact (measurePreserving_add_left volume x).comp Φ.symm.measurePreserving

lemma chartMap_measurableEmbedding (x : E) (Φ : E ≃ₗᵢ[ℝ] E) :
    MeasurableEmbedding (chartMap x Φ) :=
  (Φ.symm.toHomeomorph.trans (Homeomorph.addLeft x)).measurableEmbedding

lemma contDiff_chartMap (x : E) (Φ : E ≃ₗᵢ[ℝ] E) {n : WithTop ℕ∞} : ContDiff ℝ n (chartMap x Φ) :=
  contDiff_const.add Φ.symm.toContinuousLinearEquiv.contDiff

lemma fderiv_comp_chartMap (u : E → ℝ) (z : E) :
    ‖fderiv ℝ (fun z => u (chartMap x Φ z)) z‖ = ‖fderiv ℝ u (chartMap x Φ z)‖ := by
  have h1 : (fun z => u (chartMap x Φ z)) = (fun y => u (x + y)) ∘ Φ.symm := rfl
  rw [h1]
  have := (Φ.symm.toContinuousLinearEquiv).comp_right_fderiv (f := fun y => u (x + y)) (x := z)
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at this
  rw [this, fderiv_comp_add_left]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

end rot

end Sobolev
