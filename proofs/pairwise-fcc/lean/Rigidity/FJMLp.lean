-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.FJM
import Rigidity.PiolaSplitLp
import Rigidity.KornLp

/-!
# Geometric rigidity (Theorem 3.1, Friesecke–James–Müller) for `1 < p < ∞`, with a general matrix

For a bounded, connected `(L,R)`-Lipschitz set `Ω ⊂ ℝⁿ` and `u ∈ W^{1,p}(Ω; ℝⁿ)`, `1 < p < ∞`:
`min_A ∫_Ω |Du - A|^p ≤ C ∫_Ω dist^p(Du, SO(n))`, `C = C(n, p, L, R)` (Frobenius norm).

The proof is that of `FJMInterior.lean` / `FJM.lean` with `p` in place of `2`; the only
ingredient which is not available for all `p` without further work is the harmonic split of
Lemma 3.7, now `PiolaSplit.lipschitz_harmonic_split_Lp` (Calderón–Zygmund).  The triangle
inequalities are done with `eLpNorm`.

## Main results

* `exists_lipschitz_truncation_SO_Lp`: Lipschitz truncation, `‖Du - Dv‖_p ≲ ‖dist(Du, SO(n))‖_p`;
* `fjm_interior_Lp`: Lemma 3.7, `eLpNorm` form, on `cube x₀ (r/2) ⊂ cube x₀ (2r)`;
* `fjm_interior_lintegral_Lp`: Lemma 3.7 in the shape used by the localization Lemma 3.2;
* `fjm_lintegral_Lp`, `fjm_Lp`: Theorem 3.1 with a general matrix, as in its proof (lower Lebesgue
  integrals / Bochner integrals); the rotation is added in `FJMAffine`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace Rigidity
namespace FJMLp

open CofDist TruncationSO FJMInterior KornProof

variable {n : ℕ}

/-! ### Auxiliary lemmas -/

lemma enorm_rpow_of_nonneg {a : ℝ} (ha : 0 ≤ a) {p : ℝ} (hp : 0 ≤ p) :
    ‖a‖ₑ ^ p = ENNReal.ofReal (a ^ p) := by
  rw [Real.eNorm_of_nonneg ha, ENNReal.ofReal_rpow_of_nonneg ha hp]

lemma integrable_rpow_of_memLp {μ : Measure (E n)} {f : E n → ℝ} (h0 : ∀ x, 0 ≤ f x) {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) : Integrable (fun x => f x ^ p) μ := by
  have := hf.integrable_norm_rpow (by simp [hp]) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (h0 _)] using this

lemma eLpNorm_eq_ofReal_integral_rpow {μ : Measure (E n)} {f : E n → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (hfm : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) (hi : Integrable (fun x => f x ^ p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ x, f x ^ p ∂μ) ^ (1 / p)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top hfm,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [enorm_rpow_of_nonneg (h0 _) hp.le]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by have := h0 x; positivity),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => by have := h0 x; positivity)
      (by positivity)]

lemma fnorm_jacL_eq_norm_matVec (G : Fin n → Fin n → E n → ℝ) (x : E n) :
    fnorm (jacL G x) = ‖matVec fun i j => G i j x‖ := by
  rw [fnorm_jacL, Truncation.matNorm, norm_matVec]

lemma memLp_fnorm_jacL {μ : Measure (E n)} {P : ℝ≥0∞} (hP : 1 ≤ P)
    {G : Fin n → Fin n → E n → ℝ} (hG : ∀ i j, MemLp (G i j) P μ) :
    MemLp (fun x => fnorm (jacL G x)) P μ := by
  simp_rw [fnorm_jacL_eq_norm_matVec]
  exact (memLp_matVec hP hG).norm

lemma distSO_le_fnorm_add (F : E n →L[ℝ] E n) : distSO F ≤ fnorm F + √n :=
  (distSO_le_fnorm_sub_one F).trans ((fnorm_sub_le F 1).trans_eq (by rw [fnorm_one]))

lemma memLp_distSO_jacL {μ : Measure (E n)} [IsFiniteMeasure μ] {P : ℝ≥0∞} (hP : 1 ≤ P)
    {G : Fin n → Fin n → E n → ℝ} (hG : ∀ i j, MemLp (G i j) P μ) :
    MemLp (fun x => distSO (jacL G x)) P μ := by
  have hm : AEStronglyMeasurable (fun x => distSO (jacL G x)) μ :=
    continuous_distSO.comp_aestronglyMeasurable
      (aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable)
  apply (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hP).ne').mpr
  refine (eLpNorm_mono_real hm (g := fun x => fnorm (jacL G x) + √n) fun x => ?_).trans_lt
    ((memLp_fnorm_jacL hP hG).add (memLp_const (√n : ℝ))).eLpNorm_lt_top
  rw [Real.norm_of_nonneg (distSO_nonneg _)]
  exact distSO_le_fnorm_add _

/-! ### Lipschitz truncation, `L^p` -/

/-- **Lipschitz truncation controlled by `dist(Du, SO(n))`**, `1 ≤ p < ∞`: for
`u ∈ W^{1,p}(Q; ℝⁿ)` there is an `L`-Lipschitz `v` with
`‖Du - Dv‖_{L^p(Q)} ≤ C ‖dist(Du, SO(n))‖_{L^p(Q)}`, `L, C` depending only on `n, p`. -/
theorem exists_lipschitz_truncation_SO_Lp [NeZero n] {p : ℝ} (hp : 1 ≤ p) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ (x₀ : E n) (s : ℝ), 0 < s →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict (cube x₀ s))) →
      (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict (cube x₀ s))) →
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) (cube x₀ s)) →
      ∃ v : E n → E n, LipschitzWith (Real.toNNReal L) v ∧
        eLpNorm (fun x => fnorm (jacL G x - fderiv ℝ v x)) (ENNReal.ofReal p)
            (volume.restrict (cube x₀ s)) ≤
          ENNReal.ofReal C * eLpNorm (fun x => distSO (jacL G x)) (ENNReal.ofReal p)
            (volume.restrict (cube x₀ s)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C0, hC0, hT⟩ := Truncation.lipschitz_truncation_vec (n := n) (m := n) hp
  set lam : ℝ := 2 * √(n : ℝ) with hlam_def
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hlam : 0 < lam := by positivity
  refine ⟨C0 * lam, (C0 * 2 ^ p) ^ (1 / p), by positivity, by positivity, ?_⟩
  intro x₀ s hs u G hu hG hw
  set Ω := cube x₀ s with hΩ
  set μ := volume.restrict Ω with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (volume_cube_lt_top x₀ s).ne
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  obtain ⟨v, hvL, -, hint⟩ := hT Ω (Or.inr ⟨x₀, s, hs, rfl⟩) u G hu hG hw lam hlam
  refine ⟨v, hvL, ?_⟩
  have hfG : IntegrableOn (fun x => fnorm (jacL G x) ^ p) Ω :=
    integrable_rpow_of_memLp (fun x => fnorm_nonneg _) hp0 (memLp_fnorm_jacL hP1 hG)
  have hdG : IntegrableOn (fun x => distSO (jacL G x) ^ p) Ω :=
    integrable_rpow_of_memLp (fun x => distSO_nonneg _) hp0 (memLp_distSO_jacL hP1 hG)
  set S := {x | lam < Truncation.matNorm G x} with hS
  have hSm : NullMeasurableSet (Ω ∩ S) volume := by
    have hD : AEStronglyMeasurable (fun x => Truncation.matNorm G x) (volume.restrict Ω) := by
      simp_rw [← fnorm_jacL]
      exact continuous_fnorm.comp_aestronglyMeasurable
        (aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable)
    have h := nullMeasurableSet_lt (aemeasurable_const (b := lam)) hD.aemeasurable
    rw [nullMeasurableSet_restrict (measurableSet_cube x₀ s).nullMeasurableSet] at h
    rwa [inter_comm]
  have hI : ∫ x in Ω ∩ S, Truncation.matNorm G x ^ p ≤
      2 ^ p * ∫ x in Ω, distSO (jacL G x) ^ p := by
    calc ∫ x in Ω ∩ S, Truncation.matNorm G x ^ p
        = ∫ x in Ω ∩ S, fnorm (jacL G x) ^ p := by simp_rw [fnorm_jacL]
      _ ≤ ∫ x in Ω ∩ S, 2 ^ p * distSO (jacL G x) ^ p := by
          refine setIntegral_mono_on₀ (hfG.mono_set inter_subset_left)
            (IntegrableOn.mono_set (hdG.const_mul _) inter_subset_left) hSm fun x hx => ?_
          have hx2 : 2 * √(n : ℝ) ≤ fnorm (jacL G x) := by
            rw [fnorm_jacL]; exact hx.2.le
          rw [← Real.mul_rpow zero_le_two (distSO_nonneg _)]
          exact Real.rpow_le_rpow (fnorm_nonneg _) (fnorm_le_two_mul_distSO hx2) hp0.le
      _ ≤ ∫ x in Ω, 2 ^ p * distSO (jacL G x) ^ p :=
          setIntegral_mono_set (hdG.const_mul _)
            (ae_of_all _ fun x => by simp only [Pi.zero_apply]; have := distSO_nonneg (jacL G x)
                                     positivity)
            (Filter.Eventually.of_forall inter_subset_left)
      _ = 2 ^ p * ∫ x in Ω, distSO (jacL G x) ^ p := integral_const_mul _ _
  -- pointwise a.e. identification
  have hae : (fun x => ‖fnorm (jacL G x - fderiv ℝ v x)‖ₑ ^ p) =ᵐ[μ]
      fun x => ENNReal.ofReal (Truncation.matNorm (fun i j y =>
        G i j y - fderiv ℝ (fun z => v z j) y (EuclideanSpace.single i 1)) x ^ p) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hvL.ae_differentiableAt] with x hx
    rw [enorm_rpow_of_nonneg (fnorm_nonneg _) hp0.le, fnorm_jacL_sub_fderiv hx]
  have hlint : ∫⁻ x, ‖fnorm (jacL G x - fderiv ℝ v x)‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (C0 * 2 ^ p) * ∫⁻ x, ‖distSO (jacL G x)‖ₑ ^ p ∂μ := by
    rw [lintegral_congr_ae hae]
    refine hint.trans ?_
    simp_rw [enorm_rpow_of_nonneg (distSO_nonneg _) hp0.le]
    rw [← ofReal_integral_eq_lintegral_ofReal hdG
      (ae_of_all _ fun x => by have := distSO_nonneg (jacL G x); positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C0 * ∫ x in Ω ∩ S, Truncation.matNorm G x ^ p
        ≤ C0 * (2 ^ p * ∫ x in Ω, distSO (jacL G x) ^ p) := by gcongr
      _ = _ := by ring
  have hm : AEStronglyMeasurable (fun x => fnorm (jacL G x - fderiv ℝ v x)) μ :=
    continuous_fnorm.comp_aestronglyMeasurable
      ((aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable).sub
        (measurable_fderiv ℝ v).aestronglyMeasurable)
  have hdm : AEStronglyMeasurable (fun x => distSO (jacL G x)) μ :=
    continuous_distSO.comp_aestronglyMeasurable
      (aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable)
  refine (eLpNorm_le_of_lintegral_le hm hdm hp0 hlint).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

/-! ### Lemma 3.7, `L^p` -/

/-- **Lemma 3.7 of the notes (`propFJMinterior`), `1 < p < ∞`**: for `u ∈ W^{1,p}(Q; ℝⁿ)`,
`Q = cube x₀ (2r)`, there is a matrix `A` with
`‖Du - A‖_{L^p(cube x₀ (r/2))} ≤ c ‖dist(Du, SO(n))‖_{L^p(Q)}`, `c` depending only on `n, p`. -/
theorem fjm_interior_Lp [NeZero n] {p : ℝ} (hp : 1 < p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x₀ : E n) (r : ℝ), 0 < r → ∀ (u : E n → E n)
      (G : Fin n → Fin n → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict (cube x₀ (2 * r)))) →
      (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict (cube x₀ (2 * r)))) →
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) (cube x₀ (2 * r))) →
      ∃ A : E n →L[ℝ] E n,
        eLpNorm (fun x => fnorm (jacL G x - A)) (ENNReal.ofReal p)
            (volume.restrict (cube x₀ (r / 2))) ≤
          ENNReal.ofReal c * eLpNorm (fun x => distSO (jacL G x)) (ENNReal.ofReal p)
            (volume.restrict (cube x₀ (2 * r))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨L, C1, hL, hC1, hT⟩ := exists_lipschitz_truncation_SO_Lp (n := n) hp.le
  obtain ⟨c2, hc2, hcof⟩ := exists_fnorm_sub_cofL_le (n := n) (√n * L)
  obtain ⟨c3, hc3, hH⟩ := Harmonic.harmonic_rigidity_cube n hp.le
  set K2 : ℝ := n ^ 2 * CZ.czConst n p with hK2
  have hK20 : 0 ≤ K2 := by have := CZ.czConst_nonneg (n := n) hp; positivity
  set Kv : ℝ := 1 + C1 with hKv
  have hKv0 : 0 ≤ Kv := by positivity
  set Kvw : ℝ := K2 * c2 * Kv with hKvw
  have hKvw0 : 0 ≤ Kvw := by positivity
  refine ⟨C1 + Kvw + c3 * (Kv + Kvw), by positivity, ?_⟩
  intro x₀ r hr u G hu hG hw
  set Q := cube x₀ (2 * r) with hQ
  set q := cube x₀ (r / 2) with hq
  have hqQ : q ⊆ Q := cube_mono x₀ (by linarith)
  set μ := volume.restrict Q with hμ
  set ν := volume.restrict q with hν
  have hνμ : ν ≤ μ := Measure.restrict_mono hqQ le_rfl
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (volume_cube_lt_top x₀ _).ne
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (volume_cube_lt_top x₀ _).ne
  set P := ENNReal.ofReal p with hPdef
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  set D := eLpNorm (fun x => distSO (jacL G x)) P μ with hD
  have hDfin : D ≠ ⊤ := (memLp_distSO_jacL hP1 hG).eLpNorm_ne_top
  have hJm : AEStronglyMeasurable (jacL G) μ :=
    aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable
  -- step 1: truncation
  obtain ⟨v, hvL, hv1⟩ := hT x₀ (2 * r) (by positivity) u G hu hG hw
  have hDvm : Measurable (fderiv ℝ v) := measurable_fderiv ℝ v
  have hM : ∀ x, fnorm (fderiv ℝ v x) ≤ √n * L := by
    intro x
    have h1 := norm_fderiv_le_of_lipschitz ℝ hvL (x₀ := x)
    rw [Real.coe_toNNReal L hL] at h1
    exact (fnorm_le_sqrt_mul_opNorm _).trans (by gcongr)
  have hdist : ∀ F F' : E n →L[ℝ] E n, distSO F' ≤ distSO F + fnorm (F - F') := by
    intro F F'
    have := (abs_le.1 (distSO_lipschitz F' F)).2
    have e : fnorm (F' - F) = fnorm (F - F') := by rw [← fnorm_neg, neg_sub]
    linarith
  have hdv : eLpNorm (fun x => distSO (fderiv ℝ v x)) P μ ≤ ENNReal.ofReal Kv * D := by
    calc _ ≤ eLpNorm ((fun x => distSO (jacL G x)) +
          fun x => fnorm (jacL G x - fderiv ℝ v x)) P μ :=
          eLpNorm_mono_real (continuous_distSO.measurable.comp hDvm).aestronglyMeasurable
            fun x => by
              simp only [Function.comp_apply, Pi.add_apply]
              rw [Real.norm_of_nonneg (distSO_nonneg _)]
              exact hdist _ _
      _ ≤ D + eLpNorm (fun x => fnorm (jacL G x - fderiv ℝ v x)) P μ := eLpNorm_add_le hP1
      _ ≤ D + ENNReal.ofReal C1 * D := add_le_add le_rfl hv1
      _ = ENNReal.ofReal Kv * D := by
          rw [hKv, ENNReal.ofReal_add zero_le_one hC1, ENNReal.ofReal_one]; ring
  -- step 2: harmonic split of `v`
  obtain ⟨w, -, -, hharm, -, hsplit⟩ := PiolaSplit.lipschitz_harmonic_split_Lp
    (isOpen_cube x₀ (2 * r)) (isBounded_cube x₀ (2 * r)) hp hvL
  have hcofm : AEStronglyMeasurable (fun x => fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x))) μ :=
    ((continuous_fnorm.comp (continuous_id.sub contDiff_cofL.continuous)).measurable.comp
      hDvm).aestronglyMeasurable
  have hvw : eLpNorm (fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x)) P μ ≤
      ENNReal.ofReal Kvw * D := by
    refine hsplit.trans ?_
    have hc : eLpNorm (fun x => fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x))) P μ ≤
        ENNReal.ofReal c2 * eLpNorm (fun x => distSO (fderiv ℝ v x)) P μ := by
      calc _ ≤ eLpNorm (c2 • fun x => distSO (fderiv ℝ v x)) P μ :=
            eLpNorm_mono_real hcofm fun x => by
              rw [Real.norm_of_nonneg (fnorm_nonneg _)]
              exact hcof _ (hM x)
        _ = _ := by rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hc2]
    calc ENNReal.ofReal (n ^ 2 * CZ.czConst n p) *
          eLpNorm (fun x => fnorm (fderiv ℝ v x - cofL (fderiv ℝ v x))) P μ
        ≤ ENNReal.ofReal K2 * (ENNReal.ofReal c2 * (ENNReal.ofReal Kv * D)) := by
          rw [← hK2]; gcongr; exact hc.trans (mul_le_mul' le_rfl hdv)
      _ = ENNReal.ofReal Kvw * D := by
          rw [hKvw, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ K2 * c2),
            ENNReal.ofReal_mul hK20]
          ring
  -- step 3: harmonic rigidity for `w`
  have hdw : eLpNorm (fun x => distSO (fderiv ℝ w x)) P μ ≤ ENNReal.ofReal (Kv + Kvw) * D := by
    calc _ ≤ eLpNorm ((fun x => distSO (fderiv ℝ v x)) +
          fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x)) P μ :=
          eLpNorm_mono_real
            (continuous_distSO.measurable.comp (measurable_fderiv ℝ w)).aestronglyMeasurable
            fun x => by
              simp only [Function.comp_apply, Pi.add_apply]
              rw [Real.norm_of_nonneg (distSO_nonneg _)]
              exact hdist _ _
      _ ≤ _ := eLpNorm_add_le hP1
      _ ≤ ENNReal.ofReal Kv * D + ENNReal.ofReal Kvw * D := add_le_add hdv hvw
      _ = _ := by rw [ENNReal.ofReal_add hKv0 hKvw0]; ring
  have hDwm : AEStronglyMeasurable (fun x => fnorm (fderiv ℝ w x)) μ :=
    (continuous_fnorm.measurable.comp (measurable_fderiv ℝ w)).aestronglyMeasurable
  have hvwLp : MemLp (fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x)) P μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hP1).ne').mpr <|
    hvw.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin.lt_top)
  have hcLp : MemLp (fun _ : E n => √n * L) P μ := memLp_const _
  have hwLp : MemLp (fun x => fnorm (fderiv ℝ w x)) P μ := by
    apply (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hP1).ne').mpr
    refine (eLpNorm_mono_real hDwm
      (g := (fun _ => √n * L) + fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x)) fun x => ?_).trans_lt
      (hcLp.add hvwLp).eLpNorm_lt_top
    rw [Real.norm_of_nonneg (fnorm_nonneg _), Pi.add_apply]
    have h := fnorm_sub_le (fderiv ℝ v x) (fderiv ℝ v x - fderiv ℝ w x)
    rw [sub_sub_cancel] at h
    linarith [hM x]
  have hint : IntegrableOn (fun x => fnorm (fderiv ℝ w x) ^ p) Q :=
    integrable_rpow_of_memLp (fun x => fnorm_nonneg _) hp0 hwLp
  obtain ⟨hdwi, A, hA⟩ := hH x₀ r hr w hharm hint
  have hwAm : AEStronglyMeasurable (fun x => fnorm (fderiv ℝ w x - A)) ν :=
    (continuous_fnorm.measurable.comp ((measurable_fderiv ℝ w).sub_const A)).aestronglyMeasurable
  have hwA : MemLp (fun x => fnorm (fderiv ℝ w x - A)) P ν := by
    apply (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hP1).ne').mpr
    refine (eLpNorm_mono_real hwAm
      (g := (fun x => fnorm (fderiv ℝ w x)) + fun _ => fnorm A) fun x => ?_).trans_lt
      ((hwLp.mono_measure hνμ).add (memLp_const _)).eLpNorm_lt_top
    rw [Real.norm_of_nonneg (fnorm_nonneg _)]
    exact fnorm_sub_le _ _
  have h3 : eLpNorm (fun x => fnorm (fderiv ℝ w x - A)) P ν ≤
      ENNReal.ofReal c3 * eLpNorm (fun x => distSO (fderiv ℝ w x)) P μ := by
    rw [eLpNorm_eq_ofReal_integral_rpow (fun x => fnorm_nonneg _) hwAm hp0
        (integrable_rpow_of_memLp (fun x => fnorm_nonneg _) hp0 hwA),
      eLpNorm_eq_ofReal_integral_rpow (fun x => distSO_nonneg _)
        (continuous_distSO.measurable.comp (measurable_fderiv ℝ w)).aestronglyMeasurable hp0 hdwi,
      ← ENNReal.ofReal_mul hc3]
    exact ENNReal.ofReal_le_ofReal hA
  -- step 4: assembly on `q`
  refine ⟨A, ?_⟩
  have hpt : ∀ x, fnorm (jacL G x - A) ≤ fnorm (jacL G x - fderiv ℝ v x) +
      fnorm (fderiv ℝ v x - fderiv ℝ w x) + fnorm (fderiv ℝ w x - A) := by
    intro x
    have e : jacL G x - A = (jacL G x - fderiv ℝ v x) + (fderiv ℝ v x - fderiv ℝ w x) +
        (fderiv ℝ w x - A) := by abel
    rw [e]
    exact (fnorm_add_le _ _).trans (add_le_add (fnorm_add_le _ _) le_rfl)
  have hGAm : AEStronglyMeasurable (fun x => fnorm (jacL G x - A)) ν :=
    continuous_fnorm.comp_aestronglyMeasurable
      ((hJm.mono_measure hνμ).sub aestronglyMeasurable_const)
  calc eLpNorm (fun x => fnorm (jacL G x - A)) P ν
      ≤ eLpNorm ((fun x => fnorm (jacL G x - fderiv ℝ v x)) +
          (fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x)) +
          fun x => fnorm (fderiv ℝ w x - A)) P ν :=
        eLpNorm_mono_real hGAm fun x => by
          rw [Real.norm_of_nonneg (fnorm_nonneg _)]; exact hpt x
    _ ≤ eLpNorm (fun x => fnorm (jacL G x - fderiv ℝ v x)) P ν +
          eLpNorm (fun x => fnorm (fderiv ℝ v x - fderiv ℝ w x)) P ν +
          eLpNorm (fun x => fnorm (fderiv ℝ w x - A)) P ν :=
        (eLpNorm_add_le hP1).trans (add_le_add (eLpNorm_add_le hP1) le_rfl)
    _ ≤ ENNReal.ofReal C1 * D + ENNReal.ofReal Kvw * D +
          ENNReal.ofReal c3 * (ENNReal.ofReal (Kv + Kvw) * D) := by
        gcongr
        · exact (eLpNorm_mono_measure _ hνμ).trans hv1
        · exact (eLpNorm_mono_measure _ hνμ).trans hvw
        · exact h3.trans (mul_le_mul' le_rfl hdw)
    _ = ENNReal.ofReal (C1 + Kvw + c3 * (Kv + Kvw)) * D := by
        rw [ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ C1 + Kvw)
            (by positivity : (0 : ℝ) ≤ c3 * (Kv + Kvw)), ENNReal.ofReal_add hC1 hKvw0,
          ENNReal.ofReal_mul hc3]
        ring

/-- **Lemma 3.7, `1 < p < ∞`, lintegral form on `Ω`**: for `u ∈ W^{1,p}(Ω)` and every cube with
`cube x (4r) ⊆ Ω` there is `A` with
`∫⁻_{cube x r} |Du - A|^p ≤ c ∫⁻_{cube x (4r)} dist^p(Du, SO(n))` (the shape used by the
localization Lemma 3.2 with `λ = 4`). -/
theorem fjm_interior_lintegral_Lp [NeZero n] {p : ℝ} (hp : 1 < p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {Ω : Set (E n)} (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
      (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
      ∀ (x : E n) (r : ℝ), 0 < r → cube x (4 * r) ⊆ Ω →
      ∃ A : E n →L[ℝ] E n,
        ∫⁻ y in cube x r, ENNReal.ofReal (fnorm (jacL G y - A) ^ p) ≤
          ENNReal.ofReal c * ∫⁻ y in cube x (4 * r), ENNReal.ofReal (distSO (jacL G y)) ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, hc, h⟩ := fjm_interior_Lp (n := n) hp
  refine ⟨c ^ p, by positivity, fun {Ω} u G hu hG hw x r hr hsub => ?_⟩
  have e1 : 2 * (2 * r) = 4 * r := by ring
  have e2 : 2 * r / 2 = r := by ring
  have hsub' : cube x (2 * (2 * r)) ⊆ Ω := by rwa [e1]
  have hres : volume.restrict (cube x (2 * (2 * r))) ≤ volume.restrict Ω :=
    Measure.restrict_mono hsub' le_rfl
  obtain ⟨A, hA⟩ := h x (2 * r) (by positivity) u G (fun j => (hu j).mono_measure hres)
    (fun i j => (hG i j).mono_measure hres)
    (fun i j => (hw i j).restrict (isOpen_cube _ _) hsub')
  rw [e1, e2] at hA
  refine ⟨A, ?_⟩
  have hJm : AEStronglyMeasurable (jacL G) (volume.restrict Ω) :=
    aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable
  have hQ : cube x (4 * r) ⊆ Ω := hsub
  have hq : cube x r ⊆ Ω := (cube_mono x (by linarith)).trans hsub
  have hm1 : AEStronglyMeasurable (fun y => fnorm (jacL G y - A)) (volume.restrict (cube x r)) :=
    continuous_fnorm.comp_aestronglyMeasurable
      ((hJm.mono_measure (Measure.restrict_mono hq le_rfl)).sub aestronglyMeasurable_const)
  have hm2 : AEStronglyMeasurable (fun y => distSO (jacL G y))
      (volume.restrict (cube x (4 * r))) :=
    continuous_distSO.comp_aestronglyMeasurable
      (hJm.mono_measure (Measure.restrict_mono hQ le_rfl))
  have h1 := ENNReal.rpow_le_rpow hA hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg hc hp0.le,
    eLpNorm_rpow_eq hm1 hp0, eLpNorm_rpow_eq hm2 hp0] at h1
  have eL : ∀ y, ‖fnorm (jacL G y - A)‖ₑ ^ p = ENNReal.ofReal (fnorm (jacL G y - A) ^ p) :=
    fun y => enorm_rpow_of_nonneg (fnorm_nonneg _) hp0.le
  have eR : ∀ y, ‖distSO (jacL G y)‖ₑ ^ p = ENNReal.ofReal (distSO (jacL G y)) ^ p :=
    fun y => by rw [Real.eNorm_of_nonneg (distSO_nonneg _)]
  simp only [eL, eR] at h1
  exact h1

/-! ### Theorem 3.1 -/

/-- **Geometric rigidity**, `1 < p < ∞`, with lower Lebesgue integrals. -/
theorem fjm_lintegral_Lp [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ A : E n →L[ℝ] E n,
          ∫⁻ x in Ω, ENNReal.ofReal (fnorm (jacL G x - A) ^ p) ≤
            C * ∫⁻ x in Ω, ENNReal.ofReal (distSO (jacL G x)) ^ p := by
  obtain ⟨c, -, hI⟩ := fjm_interior_lintegral_Lp (n := n) hp
  obtain ⟨C, hC, hL⟩ := Localization.localization (n := n) L R hp.le 4
    (by norm_num) (ENNReal.ofReal c) ENNReal.ofReal_ne_top
  refine ⟨C, hC, fun Ω hΩ hconn u G hu hG hw => ?_⟩
  have hm : AEStronglyMeasurable (jacL G) (volume.restrict Ω) :=
    aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable
  exact hL Ω hΩ hconn (jacL G) (fun x => ENNReal.ofReal (distSO (jacL G x))) hm
    (fun x r hr hsub => hI u G hu hG hw x r hr hsub)

/-- **Geometric rigidity (Theorem 3.1 of the notes, Friesecke–James–Müller), `1 < p < ∞`**, with a
general matrix as in its proof; see `FJMAffine.fjm_rotation_Lp` for the rotation. -/
theorem fjm_Lp [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ A : E n →L[ℝ] E n,
          ∫ x in Ω, fnorm (jacL G x - A) ^ p ≤ C * ∫ x in Ω, distSO (jacL G x) ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := fjm_lintegral_Lp (n := n) L R hp
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun Ω hΩ hconn u G hu hG hw => ?_⟩
  obtain ⟨A, hA⟩ := h Ω hΩ hconn u G hu hG hw
  refine ⟨A, ?_⟩
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hm : AEStronglyMeasurable (jacL G) (volume.restrict Ω) :=
    aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable
  have hint2 : IntegrableOn (fun x => distSO (jacL G x) ^ p) Ω :=
    integrable_rpow_of_memLp (fun _ => distSO_nonneg _) hp0 (memLp_distSO_jacL hP1 hG)
  have hm1 : AEStronglyMeasurable (fun x => fnorm (jacL G x - A) ^ p) (volume.restrict Ω) :=
    ((continuous_fnorm.comp_aestronglyMeasurable
      (hm.sub (aestronglyMeasurable_const (b := A)))).aemeasurable.pow_const p).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by
      have := fnorm_nonneg (jacL G ‹_› - A); positivity) hm1,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by
      have := distSO_nonneg (jacL G ‹_›); positivity) hint2.aestronglyMeasurable]
  have h2 : ∫⁻ x in Ω, ENNReal.ofReal (distSO (jacL G x)) ^ p =
      ∫⁻ x in Ω, ENNReal.ofReal (distSO (jacL G x) ^ p) := by
    congr 1; ext x; rw [ENNReal.ofReal_rpow_of_nonneg (distSO_nonneg _) hp0.le]
  rw [h2] at hA
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hint2.lintegral_lt_top.ne) hA

end FJMLp
end Rigidity
