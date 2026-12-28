/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CofDist
import Rigidity.Truncation

/-!
# Lipschitz truncation controlled by `dist(Du, SO(n))` (last step of Lemma 3.7, `p = 2`)

In the proof of Lemma 3.7 of the notes (`propFJMinterior`, paragraph "It only remains to
truncate") `u` is replaced by a Lipschitz truncation `v` at level `λ = 2√n`. On
`{|Du| > 2√n}` one has `|Du| ≤ 2 dist(Du, SO(n))` (`CofDist.fnorm_le_two_mul_distSO`), so the
truncation theorem (`Truncation.lipschitz_truncation_vec`, `p = 2`) gives
`∫_Q |Du - Dv|² ≤ C ∫_{Q ∩ {|Du| > 2√n}} |Du|² ≤ 4C ∫_Q dist²(Du, SO(n))`.

## Main definitions and results

* `jacL G x`: the weak Jacobian `(∂ᵢ uⱼ)` (given by the weak partials `G i j`) as a linear map.
* `fnorm_jacL`: `fnorm (jacL G x) = Truncation.matNorm G x`.
* `integrableOn_fnorm_jacL_sq`, `integrableOn_distSO_jacL_sq`: integrability on a cube.
* `exists_lipschitz_truncation_SO'`: the truncation, with the estimate of `|{u ≠ v}|` as well.
* `exists_lipschitz_truncation_SO`: the version used in Lemma 3.7.
* `exists_lipschitz_truncation_SO_distSO`: additionally `∫ dist²(Dv, SO(n)) ≤ C ∫ dist²(Du, SO(n))`.

The pointwise identification `fnorm (jacL G x - fderiv v x) = matNorm (G - ∇v) x` uses that
`v` is differentiable a.e. (Rademacher, `LipschitzWith.ae_differentiableAt`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set

noncomputable section

namespace Rigidity.TruncationSO

open CofDist Truncation

variable {n : ℕ}

/-- The Jacobian as a linear map from the weak partials `G i j = ∂ᵢ uⱼ`:
`jacL G x eᵢ = (G i j x)ⱼ`. -/
def jacL (G : Fin n → Fin n → E n → ℝ) (x : E n) : E n →L[ℝ] E n :=
  matL (Matrix.of fun j i => G i j x)

@[simp] lemma jacL_apply_single (G : Fin n → Fin n → E n → ℝ) (x : E n) (i j : Fin n) :
    jacL G x (EuclideanSpace.single i 1) j = G i j x := by
  simp [jacL]

lemma fnorm_jacL_sq (G : Fin n → Fin n → E n → ℝ) (x : E n) :
    fnorm (jacL G x) ^ 2 = ∑ i, ∑ j, G i j x ^ 2 := by
  rw [fnorm_sq_eq_sum_apply, Finset.sum_comm]
  simp

lemma fnorm_jacL (G : Fin n → Fin n → E n → ℝ) (x : E n) :
    fnorm (jacL G x) = matNorm G x := by
  rw [matNorm, ← fnorm_jacL_sq, Real.sqrt_sq (fnorm_nonneg _)]

/-- Componentwise derivative of a function differentiable at `x`. -/
lemma fderiv_component_apply {v : E n → E n} {x : E n} (hv : DifferentiableAt ℝ v x)
    (j : Fin n) (w : E n) :
    fderiv ℝ (fun z => v z j) x w = fderiv ℝ v x w j := by
  have h := ((EuclideanSpace.proj j : E n →L[ℝ] ℝ).hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  have he : (fun z => v z j) = (EuclideanSpace.proj j : E n →L[ℝ] ℝ) ∘ v := rfl
  rw [he, h]
  rfl

lemma fnorm_jacL_sub_fderiv {v : E n → E n} {x : E n} (hv : DifferentiableAt ℝ v x)
    (G : Fin n → Fin n → E n → ℝ) :
    fnorm (jacL G x - fderiv ℝ v x) = matNorm (fun i j y =>
      G i j y - fderiv ℝ (fun z => v z j) y (EuclideanSpace.single i 1)) x := by
  rw [fnorm, matNorm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [fderiv_component_apply hv]

lemma aestronglyMeasurable_jacL {μ : Measure (E n)} {G : Fin n → Fin n → E n → ℝ}
    (hG : ∀ i j, AEStronglyMeasurable (G i j) μ) :
    AEStronglyMeasurable (jacL G) μ :=
  aestronglyMeasurable_matL (G := fun x => Matrix.of fun j i => G i j x)
    fun i j => by simpa using hG j i

lemma volume_cube_lt_top (x₀ : E n) (s : ℝ) : volume (cube x₀ s) < ⊤ := by
  rw [volume_cube]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

lemma integrableOn_fnorm_jacL_sq {Ω : Set (E n)} {G : Fin n → Fin n → E n → ℝ}
    (hG : ∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => fnorm (jacL G x) ^ 2) Ω := by
  simp_rw [fnorm_jacL_sq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hG i j).integrable_sq

lemma distSO_sq_le (F : E n →L[ℝ] E n) : distSO F ^ 2 ≤ 2 * fnorm F ^ 2 + 2 * n := by
  have h1 : distSO F ≤ fnorm F + √n := by
    have := distSO_le F IsRotation.one
    have h2 := fnorm_sub_le F 1
    rw [fnorm_one] at h2
    linarith
  have h0 := distSO_nonneg F
  have hn : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have : distSO F ^ 2 ≤ (fnorm F + √n) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (fnorm F - √n)]

lemma integrableOn_distSO_jacL_sq {x₀ : E n} {s : ℝ} {G : Fin n → Fin n → E n → ℝ}
    (hG : ∀ i j, MemLp (G i j) 2 (volume.restrict (cube x₀ s))) :
    IntegrableOn (fun x => distSO (jacL G x) ^ 2) (cube x₀ s) := by
  have hm : AEStronglyMeasurable (fun x => distSO (jacL G x) ^ 2)
      (volume.restrict (cube x₀ s)) :=
    (continuous_distSO.comp_aestronglyMeasurable
      (aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable)).pow 2
  have hfin : volume (cube x₀ s) ≠ ⊤ := (volume_cube_lt_top x₀ s).ne
  refine Integrable.mono' (((integrableOn_fnorm_jacL_sq hG).const_mul 2).add
    (integrableOn_const (C := 2 * (n : ℝ)) hfin)) hm (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact distSO_sq_le _

/-- **Lipschitz truncation controlled by `dist(Du, SO(n))`**, with the measure estimate of
`{u ≠ v}`. `L` and `C` depend only on `n`. -/
theorem exists_lipschitz_truncation_SO' [NeZero n] :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ (x₀ : E n) (s : ℝ), 0 < s →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) 2 (volume.restrict (cube x₀ s))) →
      (∀ i j, MemLp (G i j) 2 (volume.restrict (cube x₀ s))) →
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) (cube x₀ s)) →
      ∃ v : E n → E n, LipschitzWith (Real.toNNReal L) v ∧
        volume {x | x ∈ cube x₀ s ∧ u x ≠ v x} ≤
          ENNReal.ofReal (C * ∫ x in cube x₀ s, distSO (jacL G x) ^ 2) ∧
        IntegrableOn (fun x => fnorm (jacL G x - fderiv ℝ v x) ^ 2) (cube x₀ s) ∧
        ∫ x in cube x₀ s, fnorm (jacL G x - fderiv ℝ v x) ^ 2 ≤
          C * ∫ x in cube x₀ s, distSO (jacL G x) ^ 2 := by
  obtain ⟨C0, hC0, hT⟩ := lipschitz_truncation_vec (n := n) (m := n) (p := 2) (by norm_num)
  set lam : ℝ := 2 * √(n : ℝ) with hlam_def
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hlam : 0 < lam := by positivity
  refine ⟨C0 * lam, 4 * C0 + 4 * (C0 / lam ^ 2), by positivity, by positivity, ?_⟩
  intro x₀ s hs u G hu hG hw
  set Ω := cube x₀ s with hΩ
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  obtain ⟨v, hvL, hvol, hint⟩ := hT Ω (Or.inr ⟨x₀, s, hs, rfl⟩) u G
    (fun j => by rw [h2]; exact hu j) (fun i j => by rw [h2]; exact hG i j) hw lam hlam
  refine ⟨v, hvL, ?_⟩
  -- the integral `I` over `{|Du| > λ}` is bounded by `4 ∫ dist²`
  set J := ∫ x in Ω, distSO (jacL G x) ^ 2 with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun x => by positivity)
  have hfG : IntegrableOn (fun x => fnorm (jacL G x) ^ 2) Ω := integrableOn_fnorm_jacL_sq hG
  have hdG : IntegrableOn (fun x => distSO (jacL G x) ^ 2) Ω := integrableOn_distSO_jacL_sq hG
  set S := {x | lam < matNorm G x} with hS
  have hSm : NullMeasurableSet (Ω ∩ S) volume := by
    have hD : AEStronglyMeasurable (fun x => matNorm G x) (volume.restrict Ω) := by
      simp_rw [← fnorm_jacL]
      exact continuous_fnorm.comp_aestronglyMeasurable
        (aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable)
    have h := nullMeasurableSet_lt (aemeasurable_const (b := lam)) hD.aemeasurable
    rw [nullMeasurableSet_restrict (measurableSet_cube x₀ s).nullMeasurableSet] at h
    rwa [inter_comm]
  have hI : ∫ x in Ω ∩ S, matNorm G x ^ (2 : ℝ) ≤ 4 * J := by
    calc ∫ x in Ω ∩ S, matNorm G x ^ (2 : ℝ)
        = ∫ x in Ω ∩ S, fnorm (jacL G x) ^ 2 := by simp_rw [Real.rpow_two, fnorm_jacL]
      _ ≤ ∫ x in Ω ∩ S, 4 * distSO (jacL G x) ^ 2 := by
          refine setIntegral_mono_on₀ (hfG.mono_set inter_subset_left)
            (IntegrableOn.mono_set (hdG.const_mul 4) inter_subset_left) hSm fun x hx => ?_
          have hx2 : 2 * √(n : ℝ) ≤ fnorm (jacL G x) := by
            rw [fnorm_jacL]; exact hx.2.le
          have := fnorm_le_two_mul_distSO hx2
          have h0 := fnorm_nonneg (jacL G x)
          nlinarith
      _ ≤ ∫ x in Ω, 4 * distSO (jacL G x) ^ 2 :=
          setIntegral_mono_set (hdG.const_mul 4)
            (ae_of_all _ fun x => by simp only [Pi.zero_apply]; positivity)
            (Filter.Eventually.of_forall inter_subset_left)
      _ = 4 * J := integral_const_mul _ _
  have hI0 : 0 ≤ ∫ x in Ω ∩ S, matNorm G x ^ (2 : ℝ) :=
    setIntegral_nonneg_of_ae_restrict
      (ae_of_all _ fun x => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  refine ⟨?_, ?_⟩
  · refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_two]
    calc C0 / lam ^ 2 * ∫ x in Ω ∩ S, matNorm G x ^ (2 : ℝ) ≤ C0 / lam ^ 2 * (4 * J) := by
          gcongr
      _ ≤ (4 * C0 + 4 * (C0 / lam ^ 2)) * J := by
          have : 0 ≤ 4 * C0 * J := by positivity
          nlinarith
  -- pointwise a.e. identification
  have hae : (fun x => ENNReal.ofReal (fnorm (jacL G x - fderiv ℝ v x) ^ 2)) =ᵐ[volume.restrict Ω]
      fun x => ENNReal.ofReal (matNorm (fun i j y =>
        G i j y - fderiv ℝ (fun z => v z j) y (EuclideanSpace.single i 1)) x ^ (2 : ℝ)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hvL.ae_differentiableAt] with x hx
    rw [fnorm_jacL_sub_fderiv hx, Real.rpow_two]
  have hlint : ∫⁻ x in Ω, ENNReal.ofReal (fnorm (jacL G x - fderiv ℝ v x) ^ 2) ≤
      ENNReal.ofReal (C0 * (4 * J)) := by
    rw [lintegral_congr_ae hae]
    refine hint.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  have hm : AEStronglyMeasurable (fun x => fnorm (jacL G x - fderiv ℝ v x) ^ 2)
      (volume.restrict Ω) :=
    (continuous_fnorm.comp_aestronglyMeasurable
      ((aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable).sub
        (measurable_fderiv ℝ v).aestronglyMeasurable)).pow 2
  have hpos : 0 ≤ᵐ[volume.restrict Ω] fun x => fnorm (jacL G x - fderiv ℝ v x) ^ 2 :=
    ae_of_all _ fun x => by positivity
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hpos).2
    (hlint.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpos hm]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hlint).trans ?_
  have : 0 ≤ 4 * (C0 / lam ^ 2) * J := by positivity
  nlinarith

/-- **Lipschitz truncation controlled by `dist(Du, SO(n))`** (last step of Lemma 3.7, `p = 2`):
for `u ∈ W^{1,2}(Q; ℝⁿ)` there is an `L`-Lipschitz `v` with
`∫_Q |Du - Dv|² ≤ C ∫_Q dist²(Du, SO(n))`, `L, C` depending only on `n`. -/
theorem exists_lipschitz_truncation_SO [NeZero n] :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ (x₀ : E n) (s : ℝ), 0 < s →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) 2 (volume.restrict (cube x₀ s))) →
      (∀ i j, MemLp (G i j) 2 (volume.restrict (cube x₀ s))) →
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) (cube x₀ s)) →
      ∃ v : E n → E n, LipschitzWith (Real.toNNReal L) v ∧
        IntegrableOn (fun x => fnorm (jacL G x - fderiv ℝ v x) ^ 2) (cube x₀ s) ∧
        ∫ x in cube x₀ s, fnorm (jacL G x - fderiv ℝ v x) ^ 2 ≤
          C * ∫ x in cube x₀ s, distSO (jacL G x) ^ 2 := by
  obtain ⟨L, C, hL, hC, h⟩ := exists_lipschitz_truncation_SO' (n := n)
  refine ⟨L, C, hL, hC, fun x₀ s hs u G hu hG hw => ?_⟩
  obtain ⟨v, hv, -, h2⟩ := h x₀ s hs u G hu hG hw
  exact ⟨v, hv, h2⟩

/-- `dist²(F', SO(n)) ≤ 2 dist²(F, SO(n)) + 2 |F - F'|²`. -/
lemma distSO_sq_le_of_sub (F F' : E n →L[ℝ] E n) :
    distSO F' ^ 2 ≤ 2 * distSO F ^ 2 + 2 * fnorm (F - F') ^ 2 := by
  have h := distSO_lipschitz F' F
  have h' : distSO F' ≤ distSO F + fnorm (F - F') := by
    have := (abs_le.1 h).2
    have e : fnorm (F' - F) = fnorm (F - F') := by rw [← fnorm_neg, neg_sub]
    linarith
  have h0 := distSO_nonneg F'
  have : distSO F' ^ 2 ≤ (distSO F + fnorm (F - F')) ^ 2 := pow_le_pow_left₀ h0 h' 2
  nlinarith [sq_nonneg (distSO F - fnorm (F - F'))]

/-- The truncation of `exists_lipschitz_truncation_SO`, together with
`∫_Q dist²(Dv, SO(n)) ≤ C ∫_Q dist²(Du, SO(n))`. -/
theorem exists_lipschitz_truncation_SO_distSO [NeZero n] :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ (x₀ : E n) (s : ℝ), 0 < s →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) 2 (volume.restrict (cube x₀ s))) →
      (∀ i j, MemLp (G i j) 2 (volume.restrict (cube x₀ s))) →
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) (cube x₀ s)) →
      ∃ v : E n → E n, LipschitzWith (Real.toNNReal L) v ∧
        volume {x | x ∈ cube x₀ s ∧ u x ≠ v x} ≤
          ENNReal.ofReal (C * ∫ x in cube x₀ s, distSO (jacL G x) ^ 2) ∧
        IntegrableOn (fun x => fnorm (jacL G x - fderiv ℝ v x) ^ 2) (cube x₀ s) ∧
        ∫ x in cube x₀ s, fnorm (jacL G x - fderiv ℝ v x) ^ 2 ≤
          C * ∫ x in cube x₀ s, distSO (jacL G x) ^ 2 ∧
        IntegrableOn (fun x => distSO (fderiv ℝ v x) ^ 2) (cube x₀ s) ∧
        ∫ x in cube x₀ s, distSO (fderiv ℝ v x) ^ 2 ≤
          C * ∫ x in cube x₀ s, distSO (jacL G x) ^ 2 := by
  obtain ⟨L, C, hL, hC, h⟩ := exists_lipschitz_truncation_SO' (n := n)
  refine ⟨L, 2 * C + 2, hL, by positivity, fun x₀ s hs u G hu hG hw => ?_⟩
  obtain ⟨v, hv, hvol, hi, hle⟩ := h x₀ s hs u G hu hG hw
  have hdG := integrableOn_distSO_jacL_sq hG
  have hJ0 : 0 ≤ ∫ x in cube x₀ s, distSO (jacL G x) ^ 2 :=
    setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun x => by positivity)
  have hsum : IntegrableOn (fun x => 2 * distSO (jacL G x) ^ 2 +
      2 * fnorm (jacL G x - fderiv ℝ v x) ^ 2) (cube x₀ s) :=
    (hdG.const_mul 2).add (hi.const_mul 2)
  have hdv : IntegrableOn (fun x => distSO (fderiv ℝ v x) ^ 2) (cube x₀ s) := by
    refine Integrable.mono' hsum
      ((continuous_distSO.measurable.comp (measurable_fderiv ℝ v)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact distSO_sq_le_of_sub _ _
  refine ⟨v, hv, hvol.trans (ENNReal.ofReal_le_ofReal ?_), hi, hle.trans ?_, hdv, ?_⟩
  · nlinarith
  · nlinarith
  calc ∫ x in cube x₀ s, distSO (fderiv ℝ v x) ^ 2
      ≤ ∫ x in cube x₀ s, (2 * distSO (jacL G x) ^ 2 +
          2 * fnorm (jacL G x - fderiv ℝ v x) ^ 2) :=
        setIntegral_mono hdv hsum
          fun x => distSO_sq_le_of_sub _ _
    _ = 2 * (∫ x in cube x₀ s, distSO (jacL G x) ^ 2) +
          2 * ∫ x in cube x₀ s, fnorm (jacL G x - fderiv ℝ v x) ^ 2 := by
        rw [integral_add (hdG.const_mul 2) (hi.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ (2 * C + 2) * ∫ x in cube x₀ s, distSO (jacL G x) ^ 2 := by nlinarith

end Rigidity.TruncationSO
