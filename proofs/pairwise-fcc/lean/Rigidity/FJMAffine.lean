/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.FJMLp
import Rigidity.KornAffine

/-!
# Geometric rigidity with a rotation and with an affine isometry

The proof of Theorem 3.1 of the notes (Friesecke–James–Müller, `FJMLp.fjm_Lp`, `FJM.fjm`) first
gives a matrix `A` with `∫_Ω |Du - A|^p ≤ C ∫_Ω dist^p(Du, SO(n))`.  As in its last step, `A` can be
replaced by a rotation `Q ∈ SO(n)` (the statement of Theorem 3.1), and then, as in the remark
after it, `u` is close to an affine isometry `Qx + b`:
`∫_Ω |u - (Qx + b)|^p ≤ C diam(Ω)^p ∫_Ω dist^p(Du, SO(n))`.

Proof: take a closest rotation `Q` to `A`.  Pointwise `dist(A, SO(n)) ≤ |Du - A| + dist(Du, SO(n))`
and `|Du - Q| ≤ |Du - A| + dist(A, SO(n))`, so integrating the `p`-th powers gives the estimate
for `Q` (with lower Lebesgue integrals there is no division by `|Ω|`).  The affine estimate is
the Poincaré inequality (`Sobolev.poincare_lipschitzSet_sobolev_vector`) for `u - Qx`, whose
weak partials are `G - Q`, as in `KornProof.korn_affine_Lp`.

## Main results

* `fjm_rotation_lintegral_Lp`, `fjm_rotation_Lp`, `fjm_rotation`: Theorem 3.1 with `Q ∈ SO(n)`;
* `fjm_affine_lintegral_Lp`, `fjm_affine_Lp`, `fjm_affine`: the affine variant.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace Rigidity
namespace FJMAffine

open TruncationSO FJMLp

variable {n : ℕ}

/-! ### Auxiliary lemmas -/

/-- If `f ≤ a + c` and `c ≤ a + d` pointwise (`c` constant) and `∫ a^p ≤ C ∫ d^p`, then
`∫ f^p ≤ C' ∫ d^p`. -/
lemma lintegral_rpow_le_of_le_add {μ : Measure (E n)} {p : ℝ} (hp : 1 ≤ p)
    {a d f : E n → ℝ≥0∞} (c : ℝ≥0∞) (ha : AEMeasurable a μ) (hf : ∀ x, f x ≤ a x + c)
    (hc : ∀ x, c ≤ a x + d x) {C : ℝ≥0∞} (hA : ∫⁻ x, a x ^ p ∂μ ≤ C * ∫⁻ x, d x ^ p ∂μ) :
    ∫⁻ x, f x ^ p ∂μ ≤ 2 ^ (p - 1) * (C + 2 ^ (p - 1) * (C + 1)) * ∫⁻ x, d x ^ p ∂μ := by
  have hp0 : 0 ≤ p := by linarith
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hsplit : ∀ g : E n → ℝ≥0∞, ∫⁻ x, 2 ^ (p - 1) * (a x ^ p + g x) ∂μ =
      2 ^ (p - 1) * (∫⁻ x, a x ^ p ∂μ + ∫⁻ x, g x ∂μ) := fun g => by
    rw [lintegral_const_mul' _ _ h2, lintegral_add_left' (ha.pow_const p)]
  have h1 : ∫⁻ x, f x ^ p ∂μ ≤ 2 ^ (p - 1) * (∫⁻ x, a x ^ p ∂μ + ∫⁻ _, c ^ p ∂μ) := by
    rw [← hsplit]
    exact lintegral_mono fun x =>
      (ENNReal.rpow_le_rpow (hf x) hp0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
  have hc' : ∫⁻ _, c ^ p ∂μ ≤ 2 ^ (p - 1) * (∫⁻ x, a x ^ p ∂μ + ∫⁻ x, d x ^ p ∂μ) := by
    rw [← hsplit]
    exact lintegral_mono fun x =>
      (ENNReal.rpow_le_rpow (hc x) hp0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
  calc ∫⁻ x, f x ^ p ∂μ
      ≤ 2 ^ (p - 1) * (C * ∫⁻ x, d x ^ p ∂μ +
          2 ^ (p - 1) * (C * ∫⁻ x, d x ^ p ∂μ + ∫⁻ x, d x ^ p ∂μ)) := by
        refine h1.trans ?_
        gcongr
        exact hc'.trans (by gcongr)
    _ = _ := by ring

/-- From a lower Lebesgue integral bound to a Bochner integral bound. -/
lemma integral_rpow_le_of_lintegral_le {μ : Measure (E n)} {f g : E n → ℝ} {p : ℝ} (hp : 0 < p)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hg : MemLp g (ENNReal.ofReal p) μ)
    {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ ≤ K * ∫⁻ x, ENNReal.ofReal (g x) ^ p ∂μ) :
    ∫ x, f x ^ p ∂μ ≤ K.toReal * ∫ x, g x ^ p ∂μ := by
  have hint := integrable_rpow_of_memLp hg0 hp hg
  have hg0' : ∀ x, 0 ≤ g x ^ p := fun x => Real.rpow_nonneg (hg0 x) p
  by_cases hfm : AEStronglyMeasurable (fun x => f x ^ p) μ
  · simp_rw [ENNReal.ofReal_rpow_of_nonneg (hg0 _) hp.le] at h
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => Real.rpow_nonneg (hf0 x) p) hfm,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0') hint.aestronglyMeasurable,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK hint.lintegral_lt_top.ne) h
  · rw [integral_undef fun hi => hfm hi.aestronglyMeasurable]
    exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg hg0')

/-! ### Theorem 3.1 with a rotation -/

/-- **Geometric rigidity with a rotation**, `1 < p < ∞`, with lower Lebesgue integrals. -/
theorem fjm_rotation_lintegral_Lp [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ Q : E n →L[ℝ] E n, IsRotation Q ∧
          ∫⁻ x in Ω, ENNReal.ofReal (fnorm (jacL G x - Q) ^ p) ≤
            C * ∫⁻ x in Ω, ENNReal.ofReal (distSO (jacL G x)) ^ p := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨C, hC, h⟩ := fjm_lintegral_Lp (n := n) L R hp
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  refine ⟨2 ^ (p - 1) * (C + 2 ^ (p - 1) * (C + 1)), ENNReal.mul_ne_top h2
    (ENNReal.add_ne_top.2 ⟨hC, ENNReal.mul_ne_top h2 (ENNReal.add_ne_top.2 ⟨hC, by simp⟩)⟩),
    fun Ω hΩ hconn u G hu hG hw => ?_⟩
  obtain ⟨A, hA⟩ := h Ω hΩ hconn u G hu hG hw
  obtain ⟨Q, hQ, hAQ⟩ := exists_rotation_fnorm_sub_eq A
  refine ⟨Q, hQ, ?_⟩
  have hm : AEStronglyMeasurable (jacL G) (volume.restrict Ω) :=
    aestronglyMeasurable_jacL fun i j => (hG i j).aestronglyMeasurable
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (fnorm_nonneg _) hp0] at hA ⊢
  refine lintegral_rpow_le_of_le_add hp.le (ENNReal.ofReal (distSO A))
    (a := fun x => ENNReal.ofReal (fnorm (jacL G x - A)))
    (d := fun x => ENNReal.ofReal (distSO (jacL G x)))
    (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_fnorm.comp_aestronglyMeasurable
      (hm.sub (aestronglyMeasurable_const (b := A)))).aemeasurable) (fun x => ?_) (fun x => ?_) hA
  · rw [← ENNReal.ofReal_add (fnorm_nonneg _) (distSO_nonneg _), ← hAQ]
    refine ENNReal.ofReal_le_ofReal ?_
    have := fnorm_add_le (jacL G x - A) (A - Q)
    rwa [sub_add_sub_cancel] at this
  · rw [← ENNReal.ofReal_add (fnorm_nonneg _) (distSO_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (le_abs_self _).trans (distSO_lipschitz A (jacL G x))
    rw [← fnorm_neg, neg_sub] at this
    linarith

/-- **Geometric rigidity with a rotation (Theorem 3.1 of the notes)**,
`1 < p < ∞`. -/
theorem fjm_rotation_Lp [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ Q : E n →L[ℝ] E n, IsRotation Q ∧
          ∫ x in Ω, fnorm (jacL G x - Q) ^ p ≤ C * ∫ x in Ω, distSO (jacL G x) ^ p := by
  obtain ⟨C, hC, h⟩ := fjm_rotation_lintegral_Lp (n := n) L R hp
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun Ω hΩ hconn u G hu hG hw => ?_⟩
  obtain ⟨Q, hQ, hQb⟩ := h Ω hΩ hconn u G hu hG hw
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  exact ⟨Q, hQ, integral_rpow_le_of_lintegral_le (by linarith) (fun _ => fnorm_nonneg _)
    (fun _ => distSO_nonneg _) (memLp_distSO_jacL hP1 hG) hC hQb⟩

/-- **Geometric rigidity with a rotation (Theorem 3.1 of the notes)**,
`p = 2`. -/
theorem fjm_rotation [NeZero n] (L : ℝ≥0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) 2 (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ Q : E n →L[ℝ] E n, IsRotation Q ∧
          ∫ x in Ω, fnorm (jacL G x - Q) ^ 2 ≤ C * ∫ x in Ω, distSO (jacL G x) ^ 2 := by
  obtain ⟨C, hC, h⟩ := fjm_rotation_Lp (n := n) L R one_lt_two
  refine ⟨C, hC, fun Ω hΩ hconn u G hu hG hw => ?_⟩
  have e : ENNReal.ofReal 2 = 2 := by norm_num
  obtain ⟨Q, hQ, hQb⟩ := h Ω hΩ hconn u G (fun j => by rw [e]; exact hu j)
    (fun i j => by rw [e]; exact hG i j) hw
  exact ⟨Q, hQ, by simpa only [Real.rpow_two] using hQb⟩

/-! ### The affine variant -/

/-- **Geometric rigidity, affine variant**, `1 < p < ∞`, with lower Lebesgue integrals. -/
theorem fjm_affine_lintegral_Lp [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ Q : E n →L[ℝ] E n, IsRotation Q ∧ ∃ b : E n,
          ∫⁻ x in Ω, ENNReal.ofReal (‖u x - (Q x + b)‖ ^ p) ≤
            C * ENNReal.ofReal (diam Ω) ^ p *
              ∫⁻ x in Ω, ENNReal.ofReal (distSO (jacL G x)) ^ p ∧
          ∫⁻ x in Ω, ENNReal.ofReal (fnorm (jacL G x - Q) ^ p) ≤
            C * ∫⁻ x in Ω, ENNReal.ofReal (distSO (jacL G x)) ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀, h⟩ := fjm_rotation_lintegral_Lp (n := n) L R hp
  set Wc := Sobolev.weightedPoincareConst n p (max L 1) R with hWc
  have hWc_top : Wc ≠ ⊤ := Sobolev.weightedPoincareConst_ne_top hp.le
  set K : ℝ≥0∞ := (n : ℝ≥0∞) ^ (p - 1) * Wc * (n * C₀) with hKdef
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)) hWc_top)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC₀)
  refine ⟨C₀ + K, ENNReal.add_ne_top.2 ⟨hC₀, hK⟩, fun Ω hL hconn u G hu hG hw => ?_⟩
  obtain ⟨Q, hQ, hQb⟩ := h Ω hL hconn u G hu hG hw
  set I := ∫⁻ x in Ω, ENNReal.ofReal (distSO (jacL G x)) ^ p with hI
  have hΩo := hL.isOpen
  have hb := hL.isBounded
  set μ := volume.restrict Ω with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  set P := ENNReal.ofReal p with hPdef
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hloc : ∀ {f : E n → ℝ}, MemLp f P μ → LocallyIntegrableOn f Ω := fun hf =>
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable hP1)
  -- the linear part `x ↦ Q x` is in `L^p(Ω)`, with weak partials `Q eᵢ`
  set q : Fin n → E n →L[ℝ] ℝ := fun j => (EuclideanSpace.proj j).comp Q with hq
  have hqx : ∀ j x, q j x = Q x j := fun j x => rfl
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have hℓ : ∀ j, MemLp (fun x => Q x j) P μ := fun j =>
    MemLp.of_bound (q j).continuous.aestronglyMeasurable r
      ((ae_restrict_iff' hΩo.measurableSet).2 (Filter.Eventually.of_forall fun x hx =>
        (PiLp.norm_apply_le (Q x) j).trans ((hQ.1 x).trans_le (by simpa using hr hx))))
  have hwQ : ∀ i j, DeGiorgi.HasWeakPartialDeriv i (fun _ => Q (EuclideanSpace.single i 1) j)
      (fun x => Q x j) Ω := by
    intro i j
    have := DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩo (i := i) (q j).contDiff
    rw [show (fun x => Q x j) = ⇑(q j) from rfl]
    convert this using 2 with x
    rw [ContinuousLinearMap.fderiv]
    rfl
  have hKp : ∀ {f : E n → ℝ}, MemLp f P μ → ∀ K, K ⊆ Ω → MemLp f P (volume.restrict K) :=
    fun hf K hKΩ => hf.mono_measure (Measure.restrict_mono hKΩ le_rfl)
  -- `v = u - Qx` and its weak gradient `G - Q`
  set v : E n → E n := fun x => WithLp.toLp 2 (fun j => u x j - Q x j) with hv
  set H : Fin n → E n → E n :=
    fun j x => WithLp.toLp 2 (fun i => G i j x - Q (EuclideanSpace.single i 1) j) with hH
  have hvL : ∀ j, MemLp (fun x => v x j) P μ := fun j => (hu j).sub (hℓ j)
  have hHL : ∀ j i, MemLp (fun x => H j x i) P μ := fun j i => (hG i j).sub (memLp_const _)
  have hweak : ∀ j, DeGiorgi.HasWeakGrad (H j) (fun x => v x j) Ω := fun j i =>
    KornProof.hasWeakPartialDeriv_sub hΩo (hw i j) (hwQ i j) (hloc (hu j)) (hloc (hℓ j))
      (hloc (hG i j)) (hloc (memLp_const _))
  obtain ⟨a, ha⟩ := Sobolev.poincare_lipschitzSet_sobolev_vector (ι := Fin n) hL hconn
    hp.le (u := v) (G := H) (fun K _ hKΩ j => hKp (hvL j) K hKΩ)
    (fun K _ hKΩ j i => hKp (hHL j i) K hKΩ) hweak
  simp only [Fintype.card_fin] at ha
  refine ⟨Q, hQ, a, ?_, hQb.trans (by gcongr; exact le_self_add)⟩
  -- the columns of `G - Q` are bounded by the Frobenius norm
  have hcol : ∀ j y, ‖H j y‖ ≤ fnorm (jacL G y - Q) := by
    intro j y
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (fnorm_nonneg _), fnorm_sq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have e : H j y i = (jacL G y - Q) (EuclideanSpace.single i 1) j := by simp [hH]
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2
  have hsumH : ∑ j, ∫⁻ y in Ω, ‖H j y‖ₑ ^ p ≤ n * (C₀ * I) := by
    calc ∑ j, ∫⁻ y in Ω, ‖H j y‖ₑ ^ p
        ≤ ∑ _j : Fin n, ∫⁻ y in Ω, ENNReal.ofReal (fnorm (jacL G y - Q) ^ p) :=
          Finset.sum_le_sum fun j _ => lintegral_mono fun y => by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (norm_nonneg _) (hcol j y) hp0.le)
      _ = n * ∫⁻ y in Ω, ENNReal.ofReal (fnorm (jacL G y - Q) ^ p) := by simp
      _ ≤ _ := by gcongr
  have hLHS : ∫⁻ x in Ω, ENNReal.ofReal (‖u x - (Q x + a)‖ ^ p) =
      ∫⁻ x in Ω, ‖v x - a‖ₑ ^ p := by
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    congr 3
    ext j
    simp [hv]
    ring
  rw [hLHS]
  calc ∫⁻ x in Ω, ‖v x - a‖ₑ ^ p
      ≤ (n : ℝ≥0∞) ^ (p - 1) * Wc * ENNReal.ofReal (diam Ω) ^ p * (n * (C₀ * I)) := by
        refine ha.trans ?_
        gcongr
    _ = K * ENNReal.ofReal (diam Ω) ^ p * I := by rw [hKdef]; ring
    _ ≤ (C₀ + K) * ENNReal.ofReal (diam Ω) ^ p * I := by gcongr; exact le_add_self

/-- **Geometric rigidity, affine variant (Theorem 3.1 of the notes and the remark after it)**,
`1 < p < ∞`: `u` is close to an affine isometry `x ↦ Qx + b`, `Q ∈ SO(n)`. -/
theorem fjm_affine_Lp [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ Q : E n →L[ℝ] E n, IsRotation Q ∧ ∃ b : E n,
          ∫ x in Ω, ‖u x - (Q x + b)‖ ^ p ≤
            C * diam Ω ^ p * ∫ x in Ω, distSO (jacL G x) ^ p ∧
          ∫ x in Ω, fnorm (jacL G x - Q) ^ p ≤ C * ∫ x in Ω, distSO (jacL G x) ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := fjm_affine_lintegral_Lp (n := n) L R hp
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun Ω hΩ hconn u G hu hG hw => ?_⟩
  obtain ⟨Q, hQ, b, h1, h2⟩ := h Ω hΩ hconn u G hu hG hw
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hd := memLp_distSO_jacL hP1 hG
  refine ⟨Q, hQ, b, ?_, integral_rpow_le_of_lintegral_le hp0 (fun _ => fnorm_nonneg _)
    (fun _ => distSO_nonneg _) hd hC h2⟩
  have e : (C * ENNReal.ofReal (diam Ω) ^ p).toReal = C.toReal * diam Ω ^ p := by
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal diam_nonneg]
  rw [← e]
  exact integral_rpow_le_of_lintegral_le hp0 (fun _ => norm_nonneg _) (fun _ => distSO_nonneg _)
    hd (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)) h1

/-- **Geometric rigidity, affine variant (Theorem 3.1 of the notes and the remark after it)**,
`p = 2`. -/
theorem fjm_affine [NeZero n] (L : ℝ≥0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E n)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) 2 (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ Q : E n →L[ℝ] E n, IsRotation Q ∧ ∃ b : E n,
          ∫ x in Ω, ‖u x - (Q x + b)‖ ^ 2 ≤
            C * diam Ω ^ 2 * ∫ x in Ω, distSO (jacL G x) ^ 2 ∧
          ∫ x in Ω, fnorm (jacL G x - Q) ^ 2 ≤ C * ∫ x in Ω, distSO (jacL G x) ^ 2 := by
  obtain ⟨C, hC, h⟩ := fjm_affine_Lp (n := n) L R one_lt_two
  refine ⟨C, hC, fun Ω hΩ hconn u G hu hG hw => ?_⟩
  have e : ENNReal.ofReal 2 = 2 := by norm_num
  obtain ⟨Q, hQ, b, h1, h2⟩ := h Ω hΩ hconn u G (fun j => by rw [e]; exact hu j)
    (fun i j => by rw [e]; exact hG i j) hw
  exact ⟨Q, hQ, b, by simpa only [Real.rpow_two] using h1,
    by simpa only [Real.rpow_two] using h2⟩

end FJMAffine
end Rigidity
