/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.PiolaSplit
import Rigidity.CZSplit

/-!
# Harmonic split of a Lipschitz map, `1 < p < ∞` (Lemma 3.7, general `p`)

`lipschitz_harmonic_split_Lp`: for `v : ℝⁿ → ℝⁿ` Lipschitz and `Ω` open and bounded there is `w`,
smooth with harmonic components in `Ω`, with
`‖ |Dv − Dw| ‖_{L^p(Ω)} ≤ n² C(n,p) ‖ |Dv − cof Dv| ‖_{L^p(Ω)}` (Frobenius norm).
As for `p = 2` (`PiolaSplit.lipschitz_harmonic_split`), row by row `Δv_a = div (Dv − cof Dv)_a`
(`lipschitz_piola_row`), now combined with `CZ.harmonic_split_Lp`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace Rigidity.PiolaSplit

open CofDist CZ

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- `fnorm A ≤ ∑ |entries|`. -/
lemma fnorm_le_sum_abs (A : E n →L[ℝ] E n) :
    fnorm A ≤ ∑ a, ∑ j, |A (EuclideanSpace.single j 1) a| := by
  have h0 : 0 ≤ ∑ a, ∑ j, |A (EuclideanSpace.single j 1) a| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (pow_le_pow_iff_left₀ (fnorm_nonneg A) h0 two_ne_zero).1 ?_
  rw [fnorm_sq_eq_sum_apply]
  calc ∑ a, ∑ j, A (EuclideanSpace.single j 1) a ^ 2
      ≤ ∑ a, (∑ j, |A (EuclideanSpace.single j 1) a|) ^ 2 := Finset.sum_le_sum fun a _ => by
        simp_rw [← sq_abs (A _ a)]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _
    _ ≤ (∑ a, ∑ j, |A (EuclideanSpace.single j 1) a|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **Lemma 3.7 (harmonic split of a Lipschitz map), `1 < p < ∞`.** -/
theorem lipschitz_harmonic_split_Lp {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {p : ℝ} (hp : 1 < p) {v : E n → E n} {K : ℝ≥0}
    (hv : LipschitzWith K v) :
    ∃ w : E n → E n, ContDiffOn ℝ ∞ w Ω ∧ (∀ a, ContDiffOn ℝ ∞ (fun x => w x a) Ω) ∧
      (∀ a, InnerProductSpace.HarmonicOnNhd (fun x => w x a) Ω) ∧
      (∀ x ∈ Ω, ∀ y a, fderiv ℝ w x y a = fderiv ℝ (fun x => w x a) x y) ∧
      eLpNorm (fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x)) (ENNReal.ofReal p)
          (volume.restrict Ω) ≤
        ENNReal.ofReal (n ^ 2 * czConst n p) *
          eLpNorm (fun x => fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x))) (ENNReal.ofReal p)
            (volume.restrict Ω) := by
  classical
  set μ := volume.restrict Ω with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  set P := ENNReal.ofReal p with hPdef
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  set G : E n → Matrix (Fin n) (Fin n) ℝ := fun x => toMat (fderiv ℝ v x) with hGdef
  have hGm : ∀ a j, Measurable fun x => G x a j := fun a j => measurable_fderiv_apply a j
  have hGb : ∀ x a j, |G x a j| ≤ K := fun x a j => abs_fderiv_apply_le hv x a j
  obtain ⟨B, hB⟩ := Piola.exists_bound_cof (n := n) K
  have hGmat : Measurable G :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => hGm i k
  have hcm : ∀ a j, Measurable fun x => Piola.cof (G x) a j := fun a j =>
    (Piola.continuous_cof a j).measurable.comp hGmat
  set f : Fin n → Fin n → E n → ℝ := fun a j x => G x a j - Piola.cof (G x) a j with hfdef
  have hfL : ∀ a j, MemLp (f a j) P μ := fun a j =>
    (MemLp.of_bound (hGm a j).aestronglyMeasurable K (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hGb x a j)).sub
    (MemLp.of_bound (hcm a j).aestronglyMeasurable B (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hB (G x) (hGb x) a j))
  have hGloc : ∀ a j, LocallyIntegrableOn (fun x => G x a j) Ω volume := fun a j =>
    ((memLp_top_of_bound (hGm a j).aestronglyMeasurable K (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hGb x a j) : MemLp _ ⊤ volume).locallyIntegrable
        le_top).locallyIntegrableOn Ω
  have hvloc : ∀ a, LocallyIntegrableOn (fun x => v x a) Ω volume := fun a =>
    (lipschitzWith_component hv a).continuous.locallyIntegrable.locallyIntegrableOn Ω
  -- componentwise harmonic split
  have hex : ∀ a, ∃ (wa za : E n → ℝ) (Gz : Fin n → E n → ℝ),
      (fun x => v x a) =ᵐ[μ] (fun x => wa x + za x) ∧
      ContDiffOn ℝ ∞ wa Ω ∧ InnerProductSpace.HarmonicOnNhd wa Ω ∧
      LocallyIntegrableOn za Ω volume ∧ (∀ j, MemLp (Gz j) P μ) ∧
      (∀ j, DeGiorgi.HasWeakPartialDeriv j (Gz j) za Ω) ∧
      (∀ j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x a j - Gz j x) wa Ω) ∧
      eLpNorm (nrm1 Gz) P μ ≤ ENNReal.ofReal (czConst n p) * eLpNorm (nrm1 (f a)) P μ :=
    fun a => harmonic_split_Lp hΩ hb hp (hvloc a) (fun j => hGloc a j)
      (fun j => lipschitz_hasWeakPartialDeriv hΩ hv a j) (fun j => hfL a j)
      (fun φ h1 h2 h3 => lipschitz_piola_row hΩ hv a φ h1 h2 h3)
  choose wa za Gz _h1 h2 h3 _h4 h5 _h6 h7 h8 using hex
  set w : E n → E n := fun x => WithLp.toLp 2 (fun a => wa a x) with hwdef
  have hwa : ∀ a, (fun x => w x a) = wa a := fun a => rfl
  have hwd : ∀ x ∈ Ω, DifferentiableAt ℝ w x := fun x hx =>
    differentiableAt_euclidean.2 fun a =>
      ((h2 a).differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hx)
  have hDw : ∀ x ∈ Ω, ∀ y a, fderiv ℝ w x y a = fderiv ℝ (fun x => w x a) x y :=
    fun x hx y a => (fderiv_component_apply (hwd x hx) a y).symm
  -- identification of the weak gradients with classical derivatives
  have hpd : ∀ a j, (fun x => G x a j - Gz a j x) =ᵐ[μ] BabyKorn.pd j (wa a) :=
    fun a j => BabyKorn.ae_eq_pd_of_hasWeakPartialDeriv hΩ ((h2 a).of_le (by simp)) (h7 a j)
      ((hGloc a j).sub (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((h5 a j).locallyIntegrable hP1)))
  have hall : ∀ᵐ x ∂μ, x ∈ Ω ∧ ∀ a j, G x a j - Gz a j x = BabyKorn.pd j (wa a) x :=
    (ae_restrict_mem hΩ.measurableSet).and (ae_all_iff.2 fun a => ae_all_iff.2 fun j => hpd a j)
  have hpt : ∀ x ∈ Ω, (∀ a j, G x a j - Gz a j x = BabyKorn.pd j (wa a) x) →
      ∀ a j, fderiv ℝ w x (EuclideanSpace.single j 1) a = G x a j - Gz a j x := by
    intro x hx h a j
    rw [h a j, hDw x hx, hwa]
    rfl
  -- pointwise bounds
  have hae1 : ∀ᵐ x ∂μ, ‖fnorm (fderiv ℝ v x - fderiv ℝ w x)‖ ≤ ∑ a, nrm1 (Gz a) x := by
    filter_upwards [hall] with x ⟨hx, h⟩
    rw [Real.norm_of_nonneg (fnorm_nonneg _)]
    refine (fnorm_le_sum_abs _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_apply, PiLp.sub_apply, hpt x hx h a j]
    simp [hGdef]
  have hcof : ∀ x, fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x)) ^ 2 = ∑ a, ∑ j, f a j x ^ 2 := by
    intro x
    have : fderiv ℝ v x - cofL (fderiv ℝ v x) = matL (G x - Piola.cof (G x)) := by
      rw [matL_sub, hGdef, matL_toMat]
      rfl
    rw [this, fnorm_matL_sq]
    rfl
  have hcofE : ∀ x a j, |f a j x| ≤ fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x)) := by
    intro x a j
    refine (pow_le_pow_iff_left₀ (abs_nonneg _) (fnorm_nonneg _) two_ne_zero).1 ?_
    rw [sq_abs, hcof]
    exact (Finset.single_le_sum (f := fun j => f a j x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a => ∑ j, f a j x ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  have hpt2 : ∀ a x, ‖nrm1 (f a) x‖ ≤ n * fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x)) := by
    intro a x
    rw [Real.norm_of_nonneg (nrm1_nonneg _ x)]
    calc nrm1 (f a) x ≤ ∑ _j : Fin n, fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x)) :=
          Finset.sum_le_sum fun j _ => hcofE x a j
      _ = n * fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x)) := by simp
  set Fn := fun x => fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x)) with hFn
  have hGzm : ∀ a, AEStronglyMeasurable (nrm1 (Gz a)) μ := fun a =>
    aestronglyMeasurable_nrm1 fun j => (h5 a j).aestronglyMeasurable
  have hnrmf : ∀ a, eLpNorm (nrm1 (f a)) P μ ≤ n * eLpNorm Fn P μ := by
    intro a
    refine (eLpNorm_mono_real (aestronglyMeasurable_nrm1 fun j => (hfL a j).aestronglyMeasurable)
      (hpt2 a)).trans (le_of_eq ?_)
    have e : (fun x => (n : ℝ) * Fn x) = (n : ℝ) • Fn := rfl
    rw [e, eLpNorm_const_smul, Real.eNorm_of_nonneg (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  have hmeas : AEStronglyMeasurable (fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x)) μ := by
    have hg : AEStronglyMeasurable (fun x => Real.sqrt (∑ a, ∑ j, Gz a j x ^ 2)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (Finset.univ.aestronglyMeasurable_fun_sum fun a _ =>
          Finset.univ.aestronglyMeasurable_fun_sum fun j _ =>
            (h5 a j).aestronglyMeasurable.pow 2)
    refine hg.congr ?_
    filter_upwards [hall] with x ⟨hx, h⟩
    rw [← Real.sqrt_sq (fnorm_nonneg (fderiv ℝ v x - fderiv ℝ w x)), fnorm_sq_eq_sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sub_apply, PiLp.sub_apply, hpt x hx h a j]
    simp [hGdef]
  refine ⟨w, contDiffOn_euclidean.2 h2, h2, h3, hDw, ?_⟩
  calc eLpNorm (fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x)) P μ
      ≤ eLpNorm (fun x => ∑ a, nrm1 (Gz a) x) P μ := eLpNorm_mono_ae_real
        hmeas hae1
    _ ≤ ∑ a, eLpNorm (nrm1 (Gz a)) P μ := by
        have e : (fun x => ∑ a, nrm1 (Gz a) x) = ∑ a, nrm1 (Gz a) := by
          funext x; simp [Finset.sum_apply]
        rw [e]; exact eLpNorm_sum_le hP1
    _ ≤ ∑ _a : Fin n, ENNReal.ofReal (czConst n p) * (n * eLpNorm Fn P μ) :=
        Finset.sum_le_sum fun a _ => (h8 a).trans (mul_le_mul' le_rfl (hnrmf a))
    _ = ENNReal.ofReal (n ^ 2 * czConst n p) * eLpNorm Fn P μ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg n),
          ENNReal.ofReal_natCast]
        ring

end Rigidity.PiolaSplit
