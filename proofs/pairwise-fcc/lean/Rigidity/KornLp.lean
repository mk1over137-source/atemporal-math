-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.KornWhitneyLp
import Rigidity.KornPoincare
import Rigidity.KornHarmonicLp
import Rigidity.Korn

/-!
# Korn's inequality (Theorem 2.1) for `1 < p < ∞`

For a bounded, connected `(L,R)`-Lipschitz set `Ω ⊂ ℝⁿ` and `u` with weak partial derivatives
`Gᵢⱼ = ∂ᵢ uⱼ ∈ L^p(Ω)`:
`min_{A skew} ‖Du - A‖_{L^p(Ω)} ≤ C ‖Eu‖_{L^p(Ω)}`, `C = C(n, p, L, R)` (Frobenius norm).

Proof (as for `p = 2`, `Korn.lean`): `u = w + z` (`KornHarmonic.korn_harmonic_Lp`, which rests on
the Calderón–Zygmund estimate), `‖Dz‖_p ≲ ‖Eu‖_p`; for the harmonic `w`,
`∫ dist^p |D²w|^p ≲ ∫ |Ew|^p` (`KornProof.lintegral_dist_rpow_hessSq_le`), the weighted Poincaré
inequality applied to `Dw` (`lintegral_grad_sub_rpow_le`), and the Remark for skew `A`.
The triangle inequalities are done in `L^p(Ω; ℝ^{n×n})` (`matVec`), i.e. with `eLpNorm`.

## Main results

* `korn_matrix_eLpNorm`, `korn_eLpNorm`: general matrix / skew matrix, `eLpNorm` form;
* `korn_matrix_Lp`, `korn_Lp`: the same with integrals of `|·|^p`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace Rigidity.KornProof

open Rigidity.BabyKorn

variable {d : ℕ}

/-! ### Matrices as vectors of `ℝ^{d×d}` -/

/-- A `d × d` matrix as a vector of `ℝ^{d×d}`; its norm is the Frobenius norm. -/
def matVec (M : Fin d → Fin d → ℝ) : EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 fun q => M q.1 q.2

lemma matVec_apply (M : Fin d → Fin d → ℝ) (q : Fin d × Fin d) : matVec M q = M q.1 q.2 := rfl

lemma matVec_add (M N : Fin d → Fin d → ℝ) :
    matVec (fun i j => M i j + N i j) = matVec M + matVec N := by
  ext q; simp [matVec_apply]

lemma matVec_sub (M N : Fin d → Fin d → ℝ) :
    matVec (fun i j => M i j - N i j) = matVec M - matVec N := by
  ext q; simp [matVec_apply]

lemma norm_matVec (M : Fin d → Fin d → ℝ) : ‖matVec M‖ = √(∑ i, ∑ j, M i j ^ 2) := by
  rw [EuclideanSpace.norm_eq, ← Finset.univ_product_univ, Finset.sum_product]
  simp [matVec_apply, Real.norm_eq_abs, sq_abs]

lemma abs_le_norm_matVec (M : Fin d → Fin d → ℝ) (i j : Fin d) : |M i j| ≤ ‖matVec M‖ := by
  rw [norm_matVec, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  calc M i j ^ 2 ≤ ∑ j', M i j' ^ 2 :=
        Finset.single_le_sum (f := fun j' => M i j' ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ j', M i' j' ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma norm_matVec_le_sum (M : Fin d → Fin d → ℝ) : ‖matVec M‖ ≤ ∑ i, ∑ j, |M i j| := by
  rw [norm_matVec, Real.sqrt_le_left (by positivity)]
  calc ∑ i, ∑ j, M i j ^ 2 = ∑ i, ∑ j, |M i j| ^ 2 := by simp_rw [sq_abs]
    _ ≤ ∑ i, (∑ j, |M i j|) ^ 2 := Finset.sum_le_sum fun i _ =>
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The symmetric part is a contraction for the Frobenius norm. -/
lemma norm_matVec_sym_le (M : Fin d → Fin d → ℝ) :
    ‖matVec (fun i j => (M i j + M j i) / 2)‖ ≤ ‖matVec M‖ := by
  rw [norm_matVec, norm_matVec]
  refine Real.sqrt_le_sqrt ?_
  have e : ∑ i, ∑ j, M i j ^ 2 = ∑ i, ∑ j, (M i j ^ 2 + M j i ^ 2) / 2 := by
    simp_rw [add_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => M j i ^ 2 / 2)]
    simp_rw [← Finset.sum_add_distrib]
    ring_nf
  rw [e]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    nlinarith [sq_nonneg (M i j - M j i)]

lemma enorm_matVec_rpow (M : Fin d → Fin d → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ‖matVec M‖ₑ ^ p = ENNReal.ofReal ((∑ i, ∑ j, M i j ^ 2) ^ (p / 2)) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, norm_matVec,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

lemma norm_matVec_rpow (M : Fin d → Fin d → ℝ) (p : ℝ) :
    ‖matVec M‖ ^ p = (∑ i, ∑ j, M i j ^ 2) ^ (p / 2) := by
  rw [norm_matVec, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- Pointwise: with `Â = (A - Aᵀ)/2`, `|g - Â| ≤ 2 |g - A| + |(g + gᵀ)/2|`. -/
lemma norm_matVec_sub_skew_le (g A : Fin d → Fin d → ℝ) :
    ‖matVec (fun i j => g i j - (A i j - A j i) / 2)‖ ≤
      2 * ‖matVec (fun i j => g i j - A i j)‖ + ‖matVec (fun i j => (g i j + g j i) / 2)‖ := by
  set B : Fin d → Fin d → ℝ := fun i j => g i j - A i j with hB
  have e : matVec (fun i j => g i j - (A i j - A j i) / 2) =
      matVec B - matVec (fun i j => (B i j + B j i) / 2) +
        matVec (fun i j => (g i j + g j i) / 2) := by
    ext q; simp [matVec_apply, hB]; ring
  rw [e]
  have h := norm_matVec_sym_le B
  calc _ ≤ ‖matVec B - matVec (fun i j => (B i j + B j i) / 2)‖ +
        ‖matVec (fun i j => (g i j + g j i) / 2)‖ := norm_add_le _ _
    _ ≤ ‖matVec B‖ + ‖matVec (fun i j => (B i j + B j i) / 2)‖ +
        ‖matVec (fun i j => (g i j + g j i) / 2)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by linarith

lemma aestronglyMeasurable_matVec {μ : Measure (E d)} {M : Fin d → Fin d → E d → ℝ}
    (hM : ∀ i j, AEStronglyMeasurable (M i j) μ) :
    AEStronglyMeasurable (fun x => matVec fun i j => M i j x) μ := by
  have : AEStronglyMeasurable (fun x => (fun q : Fin d × Fin d => M q.1 q.2 x)) μ := by
    rw [aestronglyMeasurable_iff_aemeasurable]
    exact aemeasurable_pi_iff.2 fun q => (hM q.1 q.2).aemeasurable
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable this

lemma eLpNorm_matVec_le_sum {μ : Measure (E d)} {P : ℝ≥0∞} (hP : 1 ≤ P)
    {M : Fin d → Fin d → E d → ℝ} (hM : ∀ i j, AEStronglyMeasurable (M i j) μ) :
    eLpNorm (fun x => matVec fun i j => M i j x) P μ ≤ ∑ i, ∑ j, eLpNorm (M i j) P μ := by
  refine (eLpNorm_mono_real (aestronglyMeasurable_matVec hM)
    (g := fun x => ∑ i, ∑ j, |M i j x|) fun x => by
      exact norm_matVec_le_sum _).trans ?_
  have e : (fun x => ∑ i, ∑ j, |M i j x|) = ∑ i, ∑ j, fun x => |M i j x| := by
    funext x; simp [Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le hP).trans (Finset.sum_le_sum fun i _ =>
    (eLpNorm_sum_le hP).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)))
  exact eLpNorm_congr_norm_ae (hM i j).norm (hM i j) (Filter.Eventually.of_forall fun x => by simp)

lemma eLpNorm_entry_le_matVec {μ : Measure (E d)} {P : ℝ≥0∞}
    {M : Fin d → Fin d → E d → ℝ} (hM : ∀ i j, AEStronglyMeasurable (M i j) μ) (i j : Fin d) :
    eLpNorm (M i j) P μ ≤ eLpNorm (fun x => matVec fun i j => M i j x) P μ :=
  eLpNorm_mono (hM i j) fun x => by
    rw [Real.norm_eq_abs]; exact abs_le_norm_matVec (fun i j => M i j x) i j

lemma memLp_matVec {μ : Measure (E d)} {P : ℝ≥0∞} (hP : 1 ≤ P)
    {M : Fin d → Fin d → E d → ℝ} (hM : ∀ i j, MemLp (M i j) P μ) :
    MemLp (fun x => matVec fun i j => M i j x) P μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hP).ne').mpr <|
  (eLpNorm_matVec_le_sum hP fun i j => (hM i j).aestronglyMeasurable).trans_lt
    (ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ => (hM i j).eLpNorm_lt_top)

lemma memLp_sym {μ : Measure (E d)} {P : ℝ≥0∞} {G : Fin d → Fin d → E d → ℝ}
    (hG : ∀ i j, MemLp (G i j) P μ) (i j : Fin d) :
    MemLp (fun x => (G i j x + G j i x) / 2) P μ := by
  have e : (fun x => (G i j x + G j i x) / 2) = fun x => (1 / 2 : ℝ) * (G i j + G j i) x := by
    funext x; simp only [Pi.add_apply]; ring
  rw [e]
  exact ((hG i j).add (hG j i)).const_mul _

/-! ### `eLpNorm` and integrals of `p`-th powers -/

lemma eLpNorm_rpow_eq {μ : Measure (E d)} {F : Type*} [NormedAddCommGroup F] {f : E d → F}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]

lemma eLpNorm_le_of_lintegral_le {μ : Measure (E d)} {F F' : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup F'] {f : E d → F} {g : E d → F'}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {p : ℝ} (hp : 0 < p)
    {K : ℝ≥0∞} (h : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ K * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ K ^ (1 / p) * eLpNorm g (ENNReal.ofReal p) μ := by
  rw [← eLpNorm_rpow_eq hf hp, ← eLpNorm_rpow_eq hg hp] at h
  have h1 := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / p)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h1

lemma integral_norm_rpow_eq {μ : Measure (E d)} {F : Type*} [NormedAddCommGroup F] {f : E d → F}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫ x, ‖f x‖ ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ ^ p).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity)
    (hf.norm.aemeasurable.pow_const p).aestronglyMeasurable, eLpNorm_rpow_eq hf hp]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

lemma integral_rpow_le_of_eLpNorm_le {μ : Measure (E d)} {F F' : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup F'] {f : E d → F} {g : E d → F'}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) (hg : MemLp g (ENNReal.ofReal p) μ)
    {K : ℝ} (hK : 0 ≤ K)
    (h : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K * eLpNorm g (ENNReal.ofReal p) μ) :
    ∫ x, ‖f x‖ ^ p ∂μ ≤ K ^ p * ∫ x, ‖g x‖ ^ p ∂μ := by
  rw [integral_norm_rpow_eq hf hp, integral_norm_rpow_eq hg.aestronglyMeasurable hp]
  have hgt : eLpNorm g (ENNReal.ofReal p) μ ≠ ⊤ := hg.eLpNorm_ne_top
  have h1 := ENNReal.rpow_le_rpow h hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg hK hp.le] at h1
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp.le hgt)) h1).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-! ### Weighted Poincaré for `Dw`, `L^p` -/

/-- Weighted Poincaré applied to the gradient of a smooth map, `1 ≤ p < ∞`. -/
theorem lintegral_grad_sub_rpow_le [NeZero d] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Ω : Set (E d)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ w : E d → E d, (∀ k, ContDiffOn ℝ ∞ (fun y => w y k) Ω) →
        ∃ A : Fin d → Fin d → ℝ,
          ∫⁻ y in Ω, ‖gradVec w y - matVec A‖ₑ ^ p ≤
            C * ∫⁻ y in Ω, ENNReal.ofReal (infDist y Ωᶜ) ^ p *
              ENNReal.ofReal (hessSq w y ^ (p / 2)) := by
  have hp0 : 0 < p := by linarith
  set C₀ : ℝ≥0∞ := (Fintype.card (Fin d × Fin d) : ℝ≥0∞) ^ p *
    Sobolev.weightedPoincareConst d p (max L 1) R
  have hC₀ : C₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
    (ENNReal.natCast_ne_top _)) (Sobolev.weightedPoincareConst_ne_top hp)
  refine ⟨C₀ * ENNReal.ofReal ((d : ℝ) ^ (p / 2)),
    ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top, fun Ω hΩ hconn w hw => ?_⟩
  obtain ⟨a, ha⟩ := Sobolev.weighted_poincare_vector hΩ hconn hp
    (gradVec_contDiffOn hΩ.isOpen hw)
  refine ⟨fun i j => a (i, j), ?_⟩
  have hA : matVec (fun i j => a (i, j)) = a := by ext q; simp [matVec_apply]
  rw [hA]
  refine ha.trans ?_
  rw [mul_assoc C₀, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl (setLIntegral_mono' hΩ.isOpen.measurableSet fun y hy => ?_)
  rw [mul_left_comm]
  gcongr
  · exact infDist_frontier_le_compl hΩ.isOpen (compl_nonempty hΩ) hy
  · have h2 := norm_fderiv_gradVec_sq_le hΩ.isOpen hw hy
    have hH := hessSq_nonneg w y
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖fderiv ℝ (gradVec w) y‖ ^ p = (‖fderiv ℝ (gradVec w) y‖ ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
      _ ≤ (d * hessSq w y) ^ (p / 2) := Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = _ := Real.mul_rpow (by positivity) hH

/-! ### Korn's inequality -/

/-- **Korn's inequality**, `1 < p < ∞`, with a general matrix, `eLpNorm` form:
`‖Du - A‖_{L^p(Ω)} ≤ C ‖Eu‖_{L^p(Ω)}` (Frobenius norm). -/
theorem korn_matrix_eLpNorm [NeZero d] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E d)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E d → E d) (G : Fin d → Fin d → E d → ℝ),
        (∀ j, LocallyIntegrableOn (fun x => u x j) Ω volume) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        ∃ A : Fin d → Fin d → ℝ,
          eLpNorm (fun x => matVec fun i j => G i j x - A i j) (ENNReal.ofReal p)
              (volume.restrict Ω) ≤
            ENNReal.ofReal C * eLpNorm (fun x => matVec fun i j => (G i j x + G j i x) / 2)
              (ENNReal.ofReal p) (volume.restrict Ω) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₁, hC₁, hW⟩ := lintegral_dist_rpow_hessSq_le (d := d) hp.le
  obtain ⟨C₂, hC₂, hP⟩ := lintegral_grad_sub_rpow_le (d := d) L R hp.le
  have hcz : 0 ≤ CZ.czConst d p := CZ.czConst_nonneg hp
  set Kz : ℝ := (d : ℝ) ^ 2 * (3 * CZ.czConst d p) * (d : ℝ) ^ 2 with hKz
  have hKz0 : 0 ≤ Kz := by positivity
  set Kp : ℝ := ((C₂ * C₁).toReal) ^ (1 / p) with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  refine ⟨Kp * (1 + Kz) + Kz, by positivity, ?_⟩
  intro Ω hL hconn u G hu hG hGp
  have hΩo := hL.isOpen
  have hb := hL.isBounded
  set μ := volume.restrict Ω with hμ
  set P := ENNReal.ofReal p with hPdef
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨w, z, Gz, -, hw, hharm, -, hGzp, -, hGw, hGzle⟩ :=
    KornHarmonic.korn_harmonic_Lp hΩo hb hp hu hG hGp
  obtain ⟨A, hA⟩ := hP Ω hL hconn w hw
  refine ⟨A, ?_⟩
  set Sv : E d → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun x => matVec fun i j => (G i j x + G j i x) / 2 with hSv
  set Zv : E d → EuclideanSpace ℝ (Fin d × Fin d) := fun x => matVec fun i j => Gz i j x with hZv
  set Wv : E d → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun x => matVec fun i j => symEnt w i j x with hWv
  set Dv : E d → EuclideanSpace ℝ (Fin d × Fin d) := fun x => gradVec w x - matVec A with hDv
  have hGm : ∀ i j, AEStronglyMeasurable (G i j) μ := fun i j => (hGp i j).aestronglyMeasurable
  have hGzm : ∀ i j, AEStronglyMeasurable (Gz i j) μ := fun i j =>
    (hGzp i j).aestronglyMeasurable
  have hSm : ∀ i j, AEStronglyMeasurable (fun x => (G i j x + G j i x) / 2) μ := fun i j =>
    (continuous_id.div_const 2).comp_aestronglyMeasurable ((hGm i j).add (hGm j i))
  have hSvm : AEStronglyMeasurable Sv μ := aestronglyMeasurable_matVec hSm
  have hZvm : AEStronglyMeasurable Zv μ := aestronglyMeasurable_matVec hGzm
  have hpdm : ∀ i j, Measurable (pd i (fun y => w y j)) := fun i j =>
    measurable_fderiv_apply_const ℝ _ _
  -- (1) `‖Dz‖_p ≲ ‖Eu‖_p`
  have hZ : eLpNorm Zv P μ ≤ ENNReal.ofReal Kz * eLpNorm Sv P μ := by
    have hS1 : ∑ k, ∑ l, eLpNorm (fun x => (G k l x + G l k x) / 2) P μ ≤
        (d : ℝ≥0∞) ^ 2 * eLpNorm Sv P μ := by
      calc _ ≤ ∑ _k : Fin d, ∑ _l : Fin d, eLpNorm Sv P μ :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
              eLpNorm_entry_le_matVec hSm k l
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc eLpNorm Zv P μ ≤ ∑ i, ∑ j, eLpNorm (Gz i j) P μ := eLpNorm_matVec_le_sum hP1 hGzm
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d,
          ENNReal.ofReal (3 * CZ.czConst d p) * ((d : ℝ≥0∞) ^ 2 * eLpNorm Sv P μ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (hGzle i j).trans (mul_le_mul' le_rfl hS1)
      _ = ENNReal.ofReal Kz * eLpNorm Sv P μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hKz,
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 * (3 * CZ.czConst d p)),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2),
            ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          ring
  -- the weak gradient of `w` is the classical one
  have hae : ∀ᵐ x ∂μ, ∀ i j, G i j x - Gz i j x = pd i (fun y => w y j) x := by
    simp only [ae_all_iff]
    intro i j
    exact ae_eq_pd_of_hasWeakPartialDeriv hΩo ((hw j).of_le (by exact_mod_cast le_top))
      (hGw i j) (locallyIntegrableOn_of_locallyIntegrable_restrict
        (((hGp i j).sub (hGzp i j)).locallyIntegrable hP1))
  -- (2) `‖Ew‖_p ≲ ‖Eu‖_p`
  have hWm : AEStronglyMeasurable Wv μ := aestronglyMeasurable_matVec (M := symEnt w)
    fun i j => (((hpdm i j).add (hpdm j i)).div_const 2).aestronglyMeasurable
  have hWS : ∀ᵐ x ∂μ, ‖Wv x‖ ≤ ‖Sv x‖ + ‖Zv x‖ := by
    filter_upwards [hae] with x hx
    have e : Wv x = Sv x - matVec (fun i j => (Gz i j x + Gz j i x) / 2) := by
      simp only [hWv, hSv, ← matVec_sub]
      congr 1; funext i j; simp only [symEnt, ← hx i j, ← hx j i]; ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_matVec_sym_le _))
  have hWle : eLpNorm Wv P μ ≤ ENNReal.ofReal (1 + Kz) * eLpNorm Sv P μ := by
    calc eLpNorm Wv P μ ≤ eLpNorm (fun x => ‖Sv x‖ + ‖Zv x‖) P μ :=
          eLpNorm_mono_ae_real hWm hWS
      _ ≤ eLpNorm (fun x => ‖Sv x‖) P μ + eLpNorm (fun x => ‖Zv x‖) P μ :=
          eLpNorm_add_le (f := fun x => ‖Sv x‖) (g := fun x => ‖Zv x‖) hP1
      _ = eLpNorm Sv P μ + eLpNorm Zv P μ := by
          rw [eLpNorm_norm Sv hSvm, eLpNorm_norm Zv hZvm]
      _ ≤ eLpNorm Sv P μ + ENNReal.ofReal Kz * eLpNorm Sv P μ := add_le_add le_rfl hZ
      _ = ENNReal.ofReal (1 + Kz) * eLpNorm Sv P μ := by
          rw [ENNReal.ofReal_add zero_le_one hKz0, ENNReal.ofReal_one]; ring
  -- (3) the harmonic part
  have hDlin : ∫⁻ x, ‖Dv x‖ₑ ^ p ∂μ ≤ C₂ * C₁ * ∫⁻ x, ‖Wv x‖ₑ ^ p ∂μ := by
    have e : ∀ x, ‖Wv x‖ₑ ^ p = ENNReal.ofReal (symSq w x ^ (p / 2)) := fun x => by
      rw [hWv, enorm_matVec_rpow _ hp0.le]; rfl
    simp_rw [e]
    calc ∫⁻ x, ‖Dv x‖ₑ ^ p ∂μ ≤ C₂ * ∫⁻ y in Ω, ENNReal.ofReal (infDist y Ωᶜ) ^ p *
          ENNReal.ofReal (hessSq w y ^ (p / 2)) := hA
      _ ≤ C₂ * (C₁ * ∫⁻ y in Ω, ENNReal.ofReal (symSq w y ^ (p / 2))) := by
          gcongr
          exact hW Ω hΩo (compl_nonempty_of_isBounded hb) w hharm
      _ = _ := by rw [mul_assoc]
  have hDm : AEStronglyMeasurable Dv μ :=
    (aestronglyMeasurable_matVec (M := fun i j x => pd i (fun y => w y j) x)
      fun i j => (hpdm i j).aestronglyMeasurable).sub aestronglyMeasurable_const
  have hD : eLpNorm Dv P μ ≤ ENNReal.ofReal Kp * eLpNorm Wv P μ := by
    have := eLpNorm_le_of_lintegral_le hDm hWm hp0 hDlin
    rwa [hKp, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC₂ hC₁)]
  -- (4) conclusion
  have hsplit : (fun x => matVec fun i j => G i j x - A i j) =ᵐ[μ] Dv + Zv := by
    filter_upwards [hae] with x hx
    ext q
    have := hx q.1 q.2
    simp only [Pi.add_apply, hDv, hZv, gradVec, PiLp.add_apply, PiLp.sub_apply, matVec_apply]
    linarith
  rw [eLpNorm_congr_ae hsplit]
  calc eLpNorm (Dv + Zv) P μ ≤ eLpNorm Dv P μ + eLpNorm Zv P μ := eLpNorm_add_le hP1
    _ ≤ ENNReal.ofReal Kp * (ENNReal.ofReal (1 + Kz) * eLpNorm Sv P μ) +
        ENNReal.ofReal Kz * eLpNorm Sv P μ :=
        add_le_add (hD.trans (mul_le_mul' le_rfl hWle)) hZ
    _ = ENNReal.ofReal (Kp * (1 + Kz) + Kz) * eLpNorm Sv P μ := by
        rw [ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ Kp * (1 + Kz)) hKz0,
          ENNReal.ofReal_mul hKp0]
        ring

/-- **Korn's inequality** (Theorem 2.1), `1 < p < ∞`, skew-symmetric matrix, `eLpNorm` form. -/
theorem korn_eLpNorm [NeZero d] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E d)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E d → E d) (G : Fin d → Fin d → E d → ℝ),
        (∀ j, LocallyIntegrableOn (fun x => u x j) Ω volume) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        ∃ A : Fin d → Fin d → ℝ, (∀ i j, A j i = -A i j) ∧
          eLpNorm (fun x => matVec fun i j => G i j x - A i j) (ENNReal.ofReal p)
              (volume.restrict Ω) ≤
            ENNReal.ofReal C * eLpNorm (fun x => matVec fun i j => (G i j x + G j i x) / 2)
              (ENNReal.ofReal p) (volume.restrict Ω) := by
  obtain ⟨C₀, hC₀, hK⟩ := korn_matrix_eLpNorm (d := d) L R hp
  refine ⟨2 * C₀ + 1, by positivity, ?_⟩
  intro Ω hL hconn u G hu hG hGp
  obtain ⟨A, hA⟩ := hK Ω hL hconn u G hu hG hGp
  refine ⟨fun i j => (A i j - A j i) / 2, fun i j => by ring, ?_⟩
  set μ := volume.restrict Ω
  set P := ENNReal.ofReal p with hPdef
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hGm : ∀ i j, AEStronglyMeasurable (G i j) μ := fun i j => (hGp i j).aestronglyMeasurable
  set Sv : E d → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun x => matVec fun i j => (G i j x + G j i x) / 2
  set Bv : E d → EuclideanSpace ℝ (Fin d × Fin d) := fun x => matVec fun i j => G i j x - A i j
  have hSvm : AEStronglyMeasurable Sv μ := aestronglyMeasurable_matVec fun i j =>
    (continuous_id.div_const 2).comp_aestronglyMeasurable ((hGm i j).add (hGm j i))
  have hBvm : AEStronglyMeasurable Bv μ := aestronglyMeasurable_matVec fun i j =>
    (hGm i j).sub aestronglyMeasurable_const
  have hm : AEStronglyMeasurable
      (fun x => matVec fun i j => G i j x - (A i j - A j i) / 2) μ :=
    aestronglyMeasurable_matVec fun i j => (hGm i j).sub aestronglyMeasurable_const
  calc eLpNorm (fun x => matVec fun i j => G i j x - (A i j - A j i) / 2) P μ
      ≤ eLpNorm ((fun x => (2 : ℝ) • ‖Bv x‖) + fun x => ‖Sv x‖) P μ :=
        eLpNorm_mono_real hm fun x => by
          simpa [smul_eq_mul] using norm_matVec_sub_skew_le (fun i j => G i j x) A
    _ ≤ eLpNorm (fun x => (2 : ℝ) • ‖Bv x‖) P μ + eLpNorm (fun x => ‖Sv x‖) P μ :=
        eLpNorm_add_le hP1
    _ = 2 * eLpNorm Bv P μ + eLpNorm Sv P μ := by
        rw [show (fun x => (2 : ℝ) • ‖Bv x‖) = (2 : ℝ) • fun x => ‖Bv x‖ from rfl,
          eLpNorm_const_smul, eLpNorm_norm Bv hBvm, eLpNorm_norm Sv hSvm,
          Real.eNorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ 2 * (ENNReal.ofReal C₀ * eLpNorm Sv P μ) + eLpNorm Sv P μ := by gcongr
    _ = ENNReal.ofReal (2 * C₀ + 1) * eLpNorm Sv P μ := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        ring

/-- **Korn's inequality**, `1 < p < ∞`, general matrix, integral form:
`∫_Ω |Du - A|^p ≤ C ∫_Ω |Eu|^p` (Frobenius norm, `|M|^p = (∑ᵢⱼ Mᵢⱼ²)^{p/2}`). -/
theorem korn_matrix_Lp [NeZero d] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E d)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E d → E d) (G : Fin d → Fin d → E d → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        ∃ A : Fin d → Fin d → ℝ,
          ∫ x in Ω, (∑ i, ∑ j, (G i j x - A i j) ^ 2) ^ (p / 2) ≤
            C * ∫ x in Ω, (∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀, hK⟩ := korn_matrix_eLpNorm (d := d) L R hp
  refine ⟨C₀ ^ p, by positivity, ?_⟩
  intro Ω hL hconn u G hu hG hGp
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨A, hA⟩ := hK Ω hL hconn u G (fun j => locallyIntegrableOn_of_locallyIntegrable_restrict
    ((hu j).locallyIntegrable hP1)) hG hGp
  refine ⟨A, ?_⟩
  have h := integral_rpow_le_of_eLpNorm_le
    (aestronglyMeasurable_matVec fun i j => (hGp i j).aestronglyMeasurable.sub
      aestronglyMeasurable_const) hp0
    (memLp_matVec hP1 (memLp_sym hGp)) hC₀ hA
  simp only [norm_matVec_rpow] at h
  exact h

/-- **Korn's inequality** (Theorem 2.1 of the notes), `1 < p < ∞`, skew-symmetric matrix,
integral form: `min_{A skew} ∫_Ω |Du - A|^p ≤ C ∫_Ω |Eu|^p`, `C = C(n, p, L, R)`. -/
theorem korn_Lp [NeZero d] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E d)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E d → E d) (G : Fin d → Fin d → E d → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        ∃ A : Fin d → Fin d → ℝ, (∀ i j, A j i = -A i j) ∧
          ∫ x in Ω, (∑ i, ∑ j, (G i j x - A i j) ^ 2) ^ (p / 2) ≤
            C * ∫ x in Ω, (∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀, hK⟩ := korn_eLpNorm (d := d) L R hp
  refine ⟨C₀ ^ p, by positivity, ?_⟩
  intro Ω hL hconn u G hu hG hGp
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨A, hskew, hA⟩ := hK Ω hL hconn u G (fun j =>
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hu j).locallyIntegrable hP1)) hG hGp
  refine ⟨A, hskew, ?_⟩
  have h := integral_rpow_le_of_eLpNorm_le
    (aestronglyMeasurable_matVec fun i j => (hGp i j).aestronglyMeasurable.sub
      aestronglyMeasurable_const) hp0
    (memLp_matVec hP1 (memLp_sym hGp)) hC₀ hA
  simp only [norm_matVec_rpow] at h
  exact h

end Rigidity.KornProof
