/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.BabyKorn

/-!
# Weak versus classical derivatives

On an open set `Ω`, a `C¹` function has its classical partial derivatives as weak partial
derivatives, and any (locally integrable) weak partial derivative agrees a.e. with the classical
one.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace Rigidity.BabyKorn

variable {d : ℕ}

/-- A smooth compactly supported cutoff, equal to `1` on a neighbourhood of a compact `K ⊆ Ω`,
with topological support in `Ω`. -/
private lemma exists_smooth_cutoff_nhds {K Ω : Set (E d)} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) :
    ∃ η : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, η y = 1) ∧
      tsupport η ⊆ Ω := by
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hδ2 : (0 : ℝ) < δ / 2 := half_pos hδ_pos
  have hK' : IsClosed (Metric.cthickening (δ / 2) K) := Metric.isClosed_cthickening
  have hsub : Metric.cthickening (δ / 2) K ⊆ Metric.thickening δ K :=
    Metric.cthickening_subset_thickening' hδ_pos (half_lt_self hδ_pos) K
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ (E d)) (s := Metric.thickening δ K)
      (t := Metric.cthickening (δ / 2) K) Metric.isOpen_thickening hK' hsub with
    ⟨η, hη_smooth, -, hη_support, hη_one_iff⟩
  refine ⟨η, contMDiff_iff_contDiff.mp hη_smooth, ?_, ?_⟩
  · intro x hx
    filter_upwards [Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ2 K hx)]
      with y hy
    exact (hη_one_iff y).1 (Metric.thickening_subset_cthickening _ _ hy)
  · rw [tsupport, hη_support]
    exact (Metric.closure_thickening_subset_cthickening δ K).trans hδΩ

/-- Classical partial derivatives of a `C¹(Ω)` function are weak partial derivatives on `Ω`. -/
theorem hasWeakPartialDeriv_of_contDiffOn {Ω : Set (E d)} (hΩ : IsOpen Ω) {f : E d → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i (pd i f) f Ω := by
  intro φ hφ hφ_supp hφ_sub
  obtain ⟨η, hη, hη1, hηΩ⟩ := exists_smooth_cutoff_nhds hφ_supp hΩ hφ_sub
  set g : E d → ℝ := fun x => η x * f x with hg_def
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact (hη.contDiffAt.of_le (by norm_num)).mul (hf.contDiffAt (hΩ.mem_nhds hx))
    · have hx' : x ∉ tsupport η := fun h => hx (hηΩ h)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(notMem_tsupport_iff_eventuallyEq).1 hx'] with y hy
      simp [g, hy]
  have hgφ := DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ (i := i) hg φ hφ hφ_supp hφ_sub
  have hloc : ∀ x ∈ tsupport φ, g =ᶠ[𝓝 x] f := by
    intro x hx
    filter_upwards [hη1 x hx] with y hy
    simp [g, hy]
  have h1 : (fun x => f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
      fun x => g x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [(hloc x hx).eq_of_nhds]
    · have : x ∉ tsupport (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        fun h => hx (tsupport_fderiv_apply_subset ℝ _ h)
      simp [image_eq_zero_of_notMem_tsupport this]
  have h2 : (fun x => pd i f x * φ x) =
      fun x => (fderiv ℝ g x) (EuclideanSpace.single i 1) * φ x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [(hloc x hx).fderiv_eq]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [h1, h2]
  exact hgφ

/-- A locally integrable function on `Ω` times a compactly supported continuous function with
topological support in `Ω` is integrable on `Ω`. -/
private lemma integrable_mul_of_locallyIntegrableOn {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {g φ : E d → ℝ} (hg : LocallyIntegrableOn g Ω) (hφ : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    Integrable (fun x => g x * φ x) (volume.restrict Ω) := by
  have hK : IntegrableOn g (tsupport φ) := hg.integrableOn_compact_subset hφ_sub hφ_supp
  have hK' : IntegrableOn (fun x => g x * φ x) (tsupport φ) :=
    hK.mul_continuousOn hφ.continuousOn hφ_supp
  refine hK'.of_forall_sdiff_eq_zero hΩ.measurableSet ?_
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx.2]

/-- A weak partial derivative of a `C¹(Ω)` function, which is locally integrable on `Ω`,
agrees a.e. on `Ω` with the classical partial derivative. -/
theorem ae_eq_pd_of_hasWeakPartialDeriv {Ω : Set (E d)} (hΩ : IsOpen Ω) {f g : E d → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) {i : Fin d} (hg : DeGiorgi.HasWeakPartialDeriv i g f Ω)
    (hgi : LocallyIntegrableOn g Ω) :
    g =ᵐ[volume.restrict Ω] pd i f := by
  have hpd := hasWeakPartialDeriv_of_contDiffOn hΩ hf i
  have hpdi : LocallyIntegrableOn (pd i f) Ω :=
    ((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
      |>.locallyIntegrableOn hΩ.measurableSet
  suffices h : ∀ᵐ x ∂(volume.restrict Ω), (g - pd i f) x = 0 by
    filter_upwards [h] with x hx
    simpa [sub_eq_zero] using hx
  rw [ae_restrict_iff' hΩ.measurableSet]
  apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ (hgi.sub hpdi)
  intro φ hφ hφ_supp hφ_sub
  have eq1 := hg φ hφ hφ_supp hφ_sub
  have eq2 := hpd φ hφ hφ_supp hφ_sub
  have h_zero : ∀ x, x ∉ Ω → φ x • (g - pd i f) x = 0 := by
    intro x hx
    have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hφ_sub h)
    simp [hφx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_zero]
  simp_rw [Pi.sub_apply, smul_eq_mul, mul_sub]
  rw [integral_sub]
  · simp_rw [mul_comm (φ _)]
    linarith
  · simpa [mul_comm] using
      integrable_mul_of_locallyIntegrableOn hΩ hgi hφ.continuous hφ_supp hφ_sub
  · simpa [mul_comm] using
      integrable_mul_of_locallyIntegrableOn hΩ hpdi hφ.continuous hφ_supp hφ_sub

end Rigidity.BabyKorn
