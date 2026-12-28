-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZPotential

/-!
# The harmonic split for `1 < p < ∞` (Lemmas 2.5 and 3.7, general `p`)

`harmonic_split_Lp`: let `Ω` be open and bounded, `u` with weak gradient `Gu` on `Ω`, and
`f ∈ L^p(Ω;ℝⁿ)` with `Δu = div f` weakly in `Ω`.  Then `u = w + z` a.e. on `Ω` with `w` smooth and
harmonic in `Ω`, and `z` with weak gradient `Gz ∈ L^p(Ω)`,
`‖ |Gz|₁ ‖_{L^p(Ω)} ≤ C(n,p) ‖ |f|₁ ‖_{L^p(Ω)}`.

Proof: extend `f` by zero, take the CZ field `G` (`exists_czField`: curl-free, `div(G − f) = 0`,
`L^p` bound), write `G = Dz` on a box containing `Ω` (`exists_potential_box`); then
`div(Du − Dz) = div f − div G = 0` in `Ω`, so `u − z` is harmonic by Weyl's lemma.
Unlike the `p = 2` version (`HarmonicSplit.harmonic_split`), `z` has no boundary condition.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace Rigidity
namespace CZ

open DeGiorgi Sobolev

variable {d : ℕ} [NeZero d]

/-- **Harmonic split, `1 < p < ∞`.** -/
theorem harmonic_split_Lp {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p : ℝ} (hp : 1 < p) {u : E d → ℝ} {Gu f : Fin d → E d → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hGu : ∀ i, LocallyIntegrableOn (Gu i) Ω volume)
    (hgrad : ∀ i, HasWeakPartialDeriv i (Gu i) u Ω)
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) (volume.restrict Ω))
    (heq : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, ∑ i, Gu i x * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) =
        ∫ x in Ω, ∑ i, f i x * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) :
    ∃ (w z : E d → ℝ) (Gz : Fin d → E d → ℝ),
      u =ᵐ[volume.restrict Ω] (fun x => w x + z x) ∧
      ContDiffOn ℝ ∞ w Ω ∧ InnerProductSpace.HarmonicOnNhd w Ω ∧
      LocallyIntegrableOn z Ω volume ∧
      (∀ i, MemLp (Gz i) (ENNReal.ofReal p) (volume.restrict Ω)) ∧
      (∀ i, HasWeakPartialDeriv i (Gz i) z Ω) ∧
      (∀ i, HasWeakPartialDeriv i (fun x => Gu i x - Gz i x) w Ω) ∧
      eLpNorm (nrm1 Gz) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal (czConst d p) * eLpNorm (nrm1 f) (ENNReal.ofReal p) (volume.restrict Ω) := by
  have hΩm := hΩ.measurableSet
  set P := ENNReal.ofReal p with hPdef
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  -- extension by zero and the CZ field
  set ft : Fin d → E d → ℝ := fun i => Ω.indicator (f i) with hft
  have hftp : ∀ i, MemLp (ft i) P := fun i =>
    (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 (hf i)
  obtain ⟨G, hGp, hcurl, hdiv, hest, happ⟩ :=
    exists_czField hp (fun i => (hftp i).aestronglyMeasurable) hftp
  -- a box containing `Ω`
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E d)
  set a : E d := WithLp.toLp 2 fun _ => -(|R| + 1) with ha
  set b : E d := WithLp.toLp 2 fun _ => |R| + 1 with hbb
  have hab : ∀ i, a i < b i := fun i => by
    simp only [ha, hbb, PiLp.toLp_apply]; linarith [abs_nonneg R]
  have hsub : Ω ⊆ Box a b := by
    intro x hx i
    have h1 := abs_le_norm x i
    have h2 : ‖x‖ ≤ R := by simpa using hR hx
    simp only [ha, hbb, PiLp.toLp_apply]
    constructor <;> linarith [le_abs_self R, neg_abs_le (x i), le_abs_self (x i)]
  have hBfin : volume (Box a b) ≠ ⊤ :=
    (isFiniteMeasure_restrict.1 (isFiniteMeasure_restrict_Box a b))
  -- the potential
  set r := min p 2 with hr
  have hr1 : 1 ≤ r := le_min hp.le (by norm_num)
  have hrP : ENNReal.ofReal r ≤ P := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hr1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1
  have hGr : ∀ i, MemLp (G i) (ENNReal.ofReal r) (volume.restrict (Box a b)) := fun i =>
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hr1').ne').mpr <|
    lt_of_le_of_lt (eLpNorm_restrict_le (hGp i).aestronglyMeasurable hrP _)
      (ENNReal.mul_lt_top (hGp i).eLpNorm_lt_top (lt_top_iff_ne_top.2
        (ENNReal.rpow_ne_top_of_nonneg (by
          rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith), sub_nonneg]
          exact one_div_le_one_div_of_le (by linarith) (min_le_left _ _)) hBfin)))
  obtain ⟨z, hzr, hzw⟩ := exists_potential_box hab hr1 hGr (happ _ hBfin)
  have hzΩ : ∀ i, HasWeakPartialDeriv i (G i) z Ω := fun i => (hzw i).restrict hΩ hsub
  have hzloc : LocallyIntegrableOn z Ω volume := by
    have : IsFiniteMeasure (volume.restrict (Box a b)) := isFiniteMeasure_restrict_Box a b
    have hint : IntegrableOn z (Box a b) := hzr.integrable hr1'
    exact (hint.mono_set hsub).locallyIntegrableOn
  have hGloc : ∀ i, LocallyIntegrableOn (G i) Ω volume := fun i =>
    ((hGp i).locallyIntegrable hP1).locallyIntegrableOn Ω
  have hfloc : ∀ i, LocallyIntegrableOn (f i) Ω volume := fun i =>
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hf i).locallyIntegrable hP1)
  -- test-function integrability
  have hT : ∀ (h : E d → ℝ), LocallyIntegrableOn h Ω volume → ∀ (ψ : E d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω → ∀ i,
      IntegrableOn (fun x => h x * fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ))) Ω volume :=
    fun h hh ψ hψ hc hs i => Weyl.integrableOn_mul_testFunction hh hΩ
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have hT0 : ∀ (h : E d → ℝ), LocallyIntegrableOn h Ω volume → ∀ (ψ : E d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      IntegrableOn (fun x => h x * ψ x) Ω volume :=
    fun h hh ψ hψ hc hs => Weyl.integrableOn_mul_testFunction hh hΩ hψ.continuous hc hs
  -- weak gradient of `u − z`
  have hw0 : ∀ i, HasWeakPartialDeriv i (fun x => Gu i x - G i x) (fun x => u x - z x) Ω := by
    intro i ψ hψ hψc hψs
    have a1 := hgrad i ψ hψ hψc hψs
    have a2 := hzΩ i ψ hψ hψc hψs
    simp only [sub_mul]
    rw [integral_sub (hT u hu ψ hψ hψc hψs i) (hT z hzloc ψ hψ hψc hψs i),
      integral_sub (hT0 _ (hGu i) ψ hψ hψc hψs) (hT0 _ (hGloc i) ψ hψ hψc hψs), a1, a2]
    ring
  -- energy identity: `div (Du − Dz) = 0` in `Ω`
  have hE : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, ∑ i, (Gu i x - G i x) * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
    intro φ hφ hc hs
    have hdφ := hdiv φ hφ hc (subset_univ _)
    rw [setIntegral_univ] at hdφ
    -- move the `div (G − f̃)` identity to `Ω`
    have hφ0 : ∀ x ∉ Ω, fderiv ℝ φ x = 0 := fun x hx =>
      fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hs h)
    have hdΩ : ∫ x in Ω, ∑ i, (G i x - f i x) * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
      rw [← hdφ, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hφ0 x hx]]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : x ∈ Ω
      · simp only [hft, indicator_of_mem hx]
      · have h0 : ∀ v, fderiv ℝ φ x v = 0 := fun v => by rw [hφ0 x hx]; rfl
        change (G i x - f i x) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
          (G i x - ft i x) * fderiv ℝ φ x (EuclideanSpace.single i 1)
        rw [h0, mul_zero, mul_zero]
    set A : E d → ℝ := fun x => ∑ i, Gu i x * fderiv ℝ φ x (EuclideanSpace.single i 1) with hA
    set B : E d → ℝ := fun x => ∑ i, f i x * fderiv ℝ φ x (EuclideanSpace.single i 1) with hB
    set C : E d → ℝ := fun x => ∑ i, (G i x - f i x) * fderiv ℝ φ x (EuclideanSpace.single i 1)
      with hC
    have i1 : ∀ (h : Fin d → E d → ℝ), (∀ i, LocallyIntegrableOn (h i) Ω volume) →
        IntegrableOn (fun x => ∑ i, h i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) Ω volume :=
      fun h hh => integrable_finsetSum _ fun i _ => hT (h i) (hh i) φ hφ hc hs i
    have iA : IntegrableOn A Ω volume := i1 Gu hGu
    have iB : IntegrableOn B Ω volume := i1 f hfloc
    have iC : IntegrableOn C Ω volume :=
      i1 (fun i x => G i x - f i x) fun i => (hGloc i).sub (hfloc i)
    have hsplit : ∀ x, ∑ i, (Gu i x - G i x) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        A x - B x - C x := by
      intro x
      simp only [hA, hB, hC]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e1 : ∫ x in Ω, (A x - B x - C x) = (∫ x in Ω, A x) - (∫ x in Ω, B x) - ∫ x in Ω, C x := by
      rw [integral_sub (f := fun x => A x - B x) (iA.sub iB) iC, integral_sub iA iB]
    simp_rw [hsplit]
    rw [e1, heq φ hφ hc hs, hdΩ, sub_self, sub_zero]
  -- Weyl's lemma
  set Gvec : E d → E d := fun x => WithLp.toLp 2 fun i => Gu i x - G i x with hGvec
  obtain ⟨g, hgae, hgs, hgh⟩ := Weyl.weyl_of_energy (G := Gvec) (f := fun x => u x - z x) hΩ
    (hu.sub hzloc)
    (fun i => by
      change LocallyIntegrableOn (fun x => Gu i x - G i x) Ω volume
      exact (hGu i).sub (hGloc i))
    (fun i => by simpa [hGvec] using hw0 i)
    (fun φ h1 h2 h3 => by simpa [hGvec] using hE φ h1 h2 h3)
  refine ⟨g, z, G, ?_, hgs, hgh, hzloc, fun i => (hGp i).restrict Ω, hzΩ, ?_, ?_⟩
  · filter_upwards [hgae] with x hx
    simp only [hx]; ring
  · intro i ψ hψ hψc hψs
    rw [← hw0 i ψ hψ hψc hψs]
    refine integral_congr_ae ?_
    filter_upwards [hgae] with x hx using by rw [hx]
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hest.trans (le_of_eq ?_))
    congr 1
    have e : nrm1 ft = Ω.indicator (nrm1 f) := by
      funext x
      by_cases hx : x ∈ Ω
      · simp [nrm1, hft, indicator_of_mem hx]
      · simp [nrm1, hft, indicator_of_notMem hx]
    rw [e, eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet]

end CZ
end Rigidity
