-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicSplit
import Rigidity.CofDist
import Rigidity.WeakClassical
import Sobolev.LipschitzWeak

/-!
# Harmonic split of a Lipschitz map via the Piola identity (Lemma 3.7, `p = 2`)

For a Lipschitz map `v : ℝⁿ → ℝⁿ` the weak Piola identity `div cof Dv = 0` gives, row by row,
`Δ v = div (Dv - cof Dv)` weakly.  Applying the scalar harmonic split
`HarmonicSplit.harmonic_split` to each component on a bounded open set `Ω` yields `v = w + z` with
`w` smooth and harmonic in `Ω` and
`∫_Ω |Dv - Dw|² ≤ ∫_Ω |Dv - cof Dv|²` (Frobenius norm).

## Main results

* `PiolaSplit.isWeakJacobian_fderiv`: a Lipschitz map has `toMat ∘ fderiv` as weak Jacobian on
  `univ` (in the sense of `Piola.IsWeakJacobian`);
* `PiolaSplit.lipschitz_harmonic_split`: the split, with integrability of `|Dv - Dw|²` and
  `|Dw|²` on `Ω` and the identification of `Dw` with the derivatives of the components of `w`.

`fderiv ℝ v` is used everywhere (Rademacher: it is the a.e. derivative); the integrands are
compared a.e. on `Ω` with the weak gradients produced by the harmonic split using
`BabyKorn.ae_eq_pd_of_hasWeakPartialDeriv`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff


noncomputable section

namespace Rigidity.PiolaSplit

open CofDist

variable {n : ℕ}

/-- Derivative of a component of a map into `E n`. -/
lemma fderiv_component_apply {f : E n → E n} {x : E n} (hf : DifferentiableAt ℝ f x)
    (a : Fin n) (y : E n) : fderiv ℝ (fun z => f z a) x y = fderiv ℝ f x y a := by
  have h := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) a).hasFDerivAt.comp x hf.hasFDerivAt
  rw [show (fun z => f z a) = (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) a) ∘ f from rfl, h.fderiv]
  rfl

lemma lipschitzWith_component {v : E n → E n} {K : ℝ≥0} (hv : LipschitzWith K v) (a : Fin n) :
    LipschitzWith K (fun x => v x a) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  calc dist (v x a) (v y a) = ‖(v x - v y) a‖ := by simp [dist_eq_norm]
    _ ≤ ‖v x - v y‖ := PiLp.norm_apply_le _ _
    _ = dist (v x) (v y) := (dist_eq_norm _ _).symm
    _ ≤ K * dist x y := hv.dist_le_mul x y

lemma abs_fderiv_apply_le {v : E n → E n} {K : ℝ≥0} (hv : LipschitzWith K v) (x : E n)
    (a j : Fin n) : |fderiv ℝ v x (EuclideanSpace.single j 1) a| ≤ K := by
  have h1 := PiLp.norm_apply_le (fderiv ℝ v x (EuclideanSpace.single j 1)) a
  have h2 := (fderiv ℝ v x).le_opNorm (EuclideanSpace.single j 1)
  have h3 := norm_fderiv_le_of_lipschitz ℝ hv (x₀ := x)
  rw [Real.norm_eq_abs] at h1
  simp at h2
  linarith

lemma measurable_fderiv_apply {v : E n → E n} (a j : Fin n) :
    Measurable fun x => fderiv ℝ v x (EuclideanSpace.single j 1) a :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) a).continuous.measurable.comp
    (measurable_fderiv_apply_const ℝ v _)

/-- For a Lipschitz map, the matrix of `fderiv` is a weak Jacobian on `univ`. -/
lemma isWeakJacobian_fderiv {v : E n → E n} {K : ℝ≥0} (hv : LipschitzWith K v) :
    Piola.IsWeakJacobian univ v (fun x => toMat (fderiv ℝ v x)) where
  locInt i := (lipschitzWith_component hv i).continuous.locallyIntegrable.locallyIntegrableOn _
  aemeas i j := (measurable_fderiv_apply i j).aestronglyMeasurable
  locBdd _ _ _ := ⟨K, fun x _ i j => abs_fderiv_apply_le hv x i j⟩
  weak i j ψ hψ hc hs := by
    have h := Sobolev.LipschitzWith.hasWeakPartialDeriv_fderiv (lipschitzWith_component hv i)
      isOpen_univ j ψ hψ hc hs
    rw [Measure.restrict_univ] at h
    rw [h]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hv.ae_differentiableAt] with x hx
    simp [toMat_apply, fderiv_component_apply hx]

/-- Weak partial derivatives of the components of a Lipschitz map. -/
lemma lipschitz_hasWeakPartialDeriv {Ω : Set (E n)} (hΩ : IsOpen Ω) {v : E n → E n} {K : ℝ≥0}
    (hv : LipschitzWith K v) (a j : Fin n) :
    DeGiorgi.HasWeakPartialDeriv j (fun x => toMat (fderiv ℝ v x) a j) (fun x => v x a) Ω := by
  intro φ h1 h2 h3
  rw [Sobolev.LipschitzWith.hasWeakPartialDeriv_fderiv (lipschitzWith_component hv a) hΩ j φ
    h1 h2 h3]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hv.ae_differentiableAt] with x hx
  simp [fderiv_component_apply hx]

open HarmonicSplit in
/-- `Δ v_a = div (Dv - cof Dv)_a` weakly in `Ω` (weak Piola identity, row `a`). -/
lemma lipschitz_piola_row {Ω : Set (E n)} (hΩ : IsOpen Ω) {v : E n → E n} {K : ℝ≥0}
    (hv : LipschitzWith K v) (a : Fin n) (φ : E n → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h2 : HasCompactSupport φ) (h3 : tsupport φ ⊆ Ω) :
    ∫ x in Ω, ∑ j, toMat (fderiv ℝ v x) a j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) =
      ∫ x in Ω, ∑ j, (toMat (fderiv ℝ v x) a j - Piola.cof (toMat (fderiv ℝ v x)) a j) *
        fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
  set G : E n → Matrix (Fin n) (Fin n) ℝ := fun x => toMat (fderiv ℝ v x) with hGdef
  have hGm : ∀ a j, Measurable fun x => G x a j := fun a j => measurable_fderiv_apply a j
  have hGb : ∀ x a j, |G x a j| ≤ K := fun x a j => abs_fderiv_apply_le hv x a j
  obtain ⟨B, hB⟩ := Piola.exists_bound_cof (n := n) K
  have hGmat : Measurable G :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => hGm i k
  have hcm : ∀ a j, Measurable fun x => Piola.cof (G x) a j := fun a j =>
    (Piola.continuous_cof a j).measurable.comp hGmat
  have hloc : ∀ (g : E n → ℝ) (M : ℝ), Measurable g → (∀ x, |g x| ≤ M) →
      LocallyIntegrableOn g Ω volume := fun g M hg hgM =>
    ((memLp_top_of_bound hg.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hgM x) : MemLp g ⊤ volume).locallyIntegrable
        le_top).locallyIntegrableOn Ω
  have hT : IsTest Ω φ := ⟨h1, h2, h3⟩
  have hint : ∀ (g : E n → ℝ), LocallyIntegrableOn g Ω volume → ∀ j,
      Integrable (fun x => g x * HarmonicSplit.pdf φ j x) (volume.restrict Ω) := fun g hg j =>
    Weyl.integrableOn_mul_testFunction hg hΩ (hT.pd_cont j) (hT.pd_compact j)
      ((tsupport_fderiv_apply_subset ℝ _).trans h3)
  have iG : Integrable (fun x => ∑ j, G x a j * HarmonicSplit.pdf φ j x) (volume.restrict Ω) :=
    integrable_finsetSum _ fun j _ => hint _ (hloc _ K (hGm a j) fun x => hGb x a j) j
  have iC : Integrable (fun x => ∑ j, Piola.cof (G x) a j * HarmonicSplit.pdf φ j x)
      (volume.restrict Ω) :=
    integrable_finsetSum _ fun j _ => hint _ (hloc _ B (hcm a j) fun x => hB (G x) (hGb x) a j) j
  have hP := Piola.weak_piola isOpen_univ (isWeakJacobian_fderiv hv) a h1 h2 (subset_univ _)
  have hP' : ∫ x in Ω, ∑ j, Piola.cof (G x) a j * HarmonicSplit.pdf φ j x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hP
    · intro x hx
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [HarmonicSplit.pdf, hT.pd_zero_of_notMem j hx]
  have hsplit : ∀ x, ∑ j, (G x a j - Piola.cof (G x) a j) * HarmonicSplit.pdf φ j x =
      ∑ j, G x a j * HarmonicSplit.pdf φ j x -
        ∑ j, Piola.cof (G x) a j * HarmonicSplit.pdf φ j x := by
    intro x
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  change ∫ x in Ω, ∑ j, G x a j * HarmonicSplit.pdf φ j x =
    ∫ x in Ω, ∑ j, (G x a j - Piola.cof (G x) a j) * HarmonicSplit.pdf φ j x
  simp_rw [hsplit]
  rw [integral_sub iG iC, hP', sub_zero]

open HarmonicSplit in
/-- **Harmonic split of a Lipschitz map** (Lemma 3.7, `p = 2`, bounded gradient case).  Let `Ω` be
open and bounded and `v : ℝⁿ → ℝⁿ` Lipschitz.  By the weak Piola identity
`Δ v = div (Dv - cof Dv)` weakly; the harmonic split gives `w`, smooth and componentwise harmonic
in `Ω`, with `∫_Ω |Dv - Dw|² ≤ ∫_Ω |Dv - cof Dv|²` (Frobenius norm, `fderiv ℝ v` the a.e.
derivative).  Also: `|Dw|²` is integrable on `Ω`, and on `Ω` the derivative of `w` is given by the
derivatives of its components. -/
theorem lipschitz_harmonic_split [NeZero n] {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {v : E n → E n} {K : ℝ≥0} (hv : LipschitzWith K v) :
    ∃ w : E n → E n, ContDiffOn ℝ ∞ w Ω ∧ (∀ a, ContDiffOn ℝ ∞ (fun x => w x a) Ω) ∧
      (∀ a, InnerProductSpace.HarmonicOnNhd (fun x => w x a) Ω) ∧
      (∀ x ∈ Ω, ∀ y a, fderiv ℝ w x y a = fderiv ℝ (fun x => w x a) x y) ∧
      IntegrableOn (fun x => fnorm (fderiv ℝ w x) ^ 2) Ω ∧
      IntegrableOn (fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2) Ω ∧
      ∫ x in Ω, fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2 ≤
        ∫ x in Ω, fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x)) ^ 2 := by
  classical
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  set G : E n → Matrix (Fin n) (Fin n) ℝ := fun x => toMat (fderiv ℝ v x) with hGdef
  have hGm : ∀ a j, Measurable fun x => G x a j := fun a j => measurable_fderiv_apply a j
  have hGb : ∀ x a j, |G x a j| ≤ K := fun x a j => abs_fderiv_apply_le hv x a j
  obtain ⟨B, hB⟩ := Piola.exists_bound_cof (n := n) K
  have hGL : ∀ a j, MemLp (fun x => G x a j) 2 (volume.restrict Ω) := fun a j =>
    MemLp.of_bound (hGm a j).aestronglyMeasurable K
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hGb x a j)
  have hGmat : Measurable G :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => hGm i k
  have hcm : ∀ a j, Measurable fun x => Piola.cof (G x) a j := fun a j =>
    (Piola.continuous_cof a j).measurable.comp hGmat
  have hcL : ∀ a j, MemLp (fun x => Piola.cof (G x) a j) 2 (volume.restrict Ω) := fun a j =>
    MemLp.of_bound (hcm a j).aestronglyMeasurable B
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB (G x) (hGb x) a j)
  set f : Fin n → Fin n → E n → ℝ := fun a j x => G x a j - Piola.cof (G x) a j with hfdef
  have hfL : ∀ a j, MemLp (f a j) 2 (volume.restrict Ω) := fun a j => (hGL a j).sub (hcL a j)
  -- the components of `v` are in `L²(Ω)`
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hvL : ∀ a, MemLp (fun x => v x a) 2 (volume.restrict Ω) := by
    intro a
    refine MemLp.of_bound (lipschitzWith_component hv a).continuous.aestronglyMeasurable
      (|v 0 a| + K * R) (ae_restrict_of_forall_mem hΩ.measurableSet fun x hx => ?_)
    have h1 := (lipschitzWith_component hv a).dist_le_mul x 0
    have h2 : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hx)
    have h3 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs]
    have h4 := abs_sub_abs_le_abs_sub (v x a) (v 0 a)
    linarith
  -- weak partial derivatives of the components and `Δ v_a = div f_a`
  have hgrad : ∀ a j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x a j) (fun x => v x a) Ω :=
    fun a j => lipschitz_hasWeakPartialDeriv hΩ hv a j
  have heq : ∀ a (φ : E n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, ∑ j, G x a j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) =
        ∫ x in Ω, ∑ j, f a j x * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) :=
    fun a φ h1 h2 h3 => lipschitz_piola_row hΩ hv a φ h1 h2 h3
  -- componentwise harmonic split
  have hex : ∀ a, ∃ (wa za : E n → ℝ) (Gz : Fin n → E n → ℝ),
      (fun x => v x a) =ᵐ[volume.restrict Ω] (fun x => wa x + za x) ∧
      ContDiffOn ℝ ∞ wa Ω ∧ InnerProductSpace.HarmonicOnNhd wa Ω ∧
      DeGiorgi.MemH01 za Ω ∧ (∀ j, MemLp (Gz j) 2 (volume.restrict Ω)) ∧
      (∀ j, DeGiorgi.HasWeakPartialDeriv j (Gz j) za Ω) ∧
      (∫ x in Ω, ∑ j, Gz j x ^ 2) ≤ ∫ x in Ω, ∑ j, f a j x ^ 2 ∧
      (∀ j, MemLp (fun x => G x a j - Gz j x) 2 (volume.restrict Ω)) ∧
      (∀ j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x a j - Gz j x) wa Ω) := fun a =>
    harmonic_split hΩ hb (hvL a) (fun j => hGL a j) (fun j => hgrad a j) (fun j => hfL a j)
      (heq a)
  choose wa za Gz _h1 h2 h3 _h4 h5 _h6 h7 h8 h9 using hex
  set w : E n → E n := fun x => WithLp.toLp 2 (fun a => wa a x) with hwdef
  have hwa : ∀ a, (fun x => w x a) = wa a := fun a => rfl
  have hwd : ∀ x ∈ Ω, DifferentiableAt ℝ w x := fun x hx =>
    differentiableAt_euclidean.2 fun a =>
      ((h2 a).differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hx)
  have hDw : ∀ x ∈ Ω, ∀ y a, fderiv ℝ w x y a = fderiv ℝ (fun x => w x a) x y :=
    fun x hx y a => (fderiv_component_apply (hwd x hx) a y).symm
  -- identification of the weak gradients with classical derivatives
  have hpd : ∀ a j, (fun x => G x a j - Gz a j x) =ᵐ[volume.restrict Ω] BabyKorn.pd j (wa a) :=
    fun a j => BabyKorn.ae_eq_pd_of_hasWeakPartialDeriv hΩ ((h2 a).of_le (by simp)) (h9 a j)
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((h8 a j).locallyIntegrable (by norm_num)))
  have hall : ∀ᵐ x ∂(volume.restrict Ω), x ∈ Ω ∧
      ∀ a j, G x a j - Gz a j x = BabyKorn.pd j (wa a) x :=
    (ae_restrict_mem hΩ.measurableSet).and (ae_all_iff.2 fun a => ae_all_iff.2 fun j => hpd a j)
  have hpt : ∀ x ∈ Ω, (∀ a j, G x a j - Gz a j x = BabyKorn.pd j (wa a) x) →
      ∀ a j, fderiv ℝ w x (EuclideanSpace.single j 1) a = G x a j - Gz a j x := by
    intro x hx h a j
    rw [h a j, hDw x hx, hwa]
    rfl
  have hae1 : (fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x) ^ 2) =ᵐ[volume.restrict Ω]
      fun x => ∑ a, ∑ j, Gz a j x ^ 2 := by
    filter_upwards [hall] with x ⟨hx, h⟩
    rw [fnorm_sq_eq_sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sub_apply, PiLp.sub_apply, hpt x hx h a j]
    simp [hGdef]
  have hae2 : (fun x => fnorm (fderiv ℝ w x) ^ 2) =ᵐ[volume.restrict Ω]
      fun x => ∑ a, ∑ j, (G x a j - Gz a j x) ^ 2 := by
    filter_upwards [hall] with x ⟨hx, h⟩
    rw [fnorm_sq_eq_sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hpt x hx h a j]
  have hcof : ∀ x, fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x)) ^ 2 = ∑ a, ∑ j, f a j x ^ 2 := by
    intro x
    have : fderiv ℝ v x - cofL (fderiv ℝ v x) = matL (G x - Piola.cof (G x)) := by
      rw [matL_sub, hGdef, matL_toMat]
      rfl
    rw [this, fnorm_matL_sq]
    rfl
  have iGz : ∀ a, Integrable (fun x => ∑ j, Gz a j x ^ 2) (volume.restrict Ω) := fun a =>
    integrable_finsetSum _ fun j _ => (h5 a j).integrable_sq
  have iF : ∀ a, Integrable (fun x => ∑ j, f a j x ^ 2) (volume.restrict Ω) := fun a =>
    integrable_finsetSum _ fun j _ => (hfL a j).integrable_sq
  refine ⟨w, contDiffOn_euclidean.2 h2, h2, h3, hDw, ?_, ?_, ?_⟩
  · refine Integrable.congr ?_ hae2.symm
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ =>
      (h8 a j).integrable_sq
  · exact (integrable_finsetSum _ fun a _ => iGz a).congr hae1.symm
  · rw [integral_congr_ae hae1, integral_finsetSum _ fun a _ => iGz a]
    simp_rw [hcof]
    rw [integral_finsetSum _ fun a _ => iF a]
    exact Finset.sum_le_sum fun a _ => h7 a

end Rigidity.PiolaSplit
