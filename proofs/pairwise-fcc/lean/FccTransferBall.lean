import Rigidity.Frobenius
import FccRigidInput

/-! Transfer the squared Frobenius estimate on a Lipschitz extension to the
operator norm cost of the original deformation on the open ball. -/

open MeasureTheory Metric
open scoped NNReal Topology

namespace Fcc

private theorem bundleProperRotation {Q : Point →L[ℝ] Point} (hQ : Rigidity.IsRotation Q) :
    ∃ R : OrthogonalMap, isRotation R ∧ R.toContinuousLinearEquiv.toContinuousLinearMap = Q := by
  let L : Point →ₗᵢ[ℝ] Point := ⟨Q, hQ.1⟩
  exact ⟨L.toLinearIsometryEquiv rfl, hQ.2, rfl⟩

private theorem frobeniusSquareBound (A : Point →L[ℝ] Point) :
    Rigidity.fnorm A ^ 2 ≤ 3 * ‖A‖ ^ 2 := by
  have h := pow_le_pow_left₀ (Rigidity.fnorm_nonneg A) (Rigidity.fnorm_le_sqrt_mul_opNorm A) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h
  simpa only [Nat.cast_ofNat] using h

private theorem equalBallDerivatives {a z : Point} {t : ℝ} {u v : Point → Point}
    (he : Set.EqOn u v (ball a t)) (hz : z ∈ ball a t) :
    fderiv ℝ u z = fderiv ℝ v z := by
  have h : u =ᶠ[𝓝 z] v := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using he hy
  exact h.fderiv_eq

private theorem integrableFrobeniusError {a : Point} {t : ℝ} {v : Point → Point}
    {D : ℝ≥0} {Q : Point →L[ℝ] Point} (hv : LipschitzWith D v) (hQ : Rigidity.IsRotation Q) :
    IntegrableOn (fun z => Rigidity.fnorm (fderiv ℝ v z - Q) ^ 2) (ball a t) := by
  refine IntegrableOn.of_bound measure_ball_lt_top ?_ (3 * ((D : ℝ) + 1) ^ 2) ?_
  · have h : Measurable (fun z => fderiv ℝ v z - Q) :=
      (measurable_fderiv ℝ v).sub measurable_const
    exact ((Rigidity.continuous_fnorm.measurable.comp h).pow_const 2).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h : ‖fderiv ℝ v z - Q‖ ≤ (D : ℝ) + 1 := (norm_sub_le _ _).trans
    (add_le_add (norm_fderiv_le_of_lipschitz ℝ hv) hQ.opNorm_le)
  exact (frobeniusSquareBound _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num))

/-- The infimum is bounded by the pointwise witness, which need not vary measurably. -/
private theorem rotationDistanceMajorant {a : Point} {t : ℝ} {u v : Point → Point}
    {g : Point → ℝ} (he : Set.EqOn u v (ball a t)) (hg : IntegrableOn g (ball a t))
    (hw : ∀ᵐ z ∂volume.restrict (ball a t), ∃ S : OrthogonalMap, isRotation S ∧ gradCost S u z ≤ g z) :
    (∫ z in ball a t, Rigidity.distSO (fderiv ℝ v z) ^ 2) ≤ 3 * ∫ z in ball a t, g z := by
  have hle : ∀ᵐ z ∂volume.restrict (ball a t), Rigidity.distSO (fderiv ℝ v z) ^ 2 ≤ 3 * g z := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hw] with z hz hwz
    obtain ⟨S, hS, hcost⟩ := hwz
    have hrot : Rigidity.IsRotation S.toContinuousLinearEquiv.toContinuousLinearMap :=
      ⟨S.norm_map, hS⟩
    rw [← equalBallDerivatives he hz]
    exact (pow_le_pow_left₀ (Rigidity.distSO_nonneg _) (Rigidity.distSO_le _ hrot) 2).trans
      ((frobeniusSquareBound _).trans (mul_le_mul_of_nonneg_left hcost (by norm_num)))
  have hi : IntegrableOn (fun z => 3 * g z) (ball a t) := hg.const_mul 3
  have hd : IntegrableOn (fun z => Rigidity.distSO (fderiv ℝ v z) ^ 2) (ball a t) := by
    refine Integrable.mono_nonneg hi ?_ (ae_of_all _ fun _ => sq_nonneg _) hle
    exact ((Rigidity.continuous_distSO.measurable.comp
      (measurable_fderiv ℝ v)).pow_const 2).aestronglyMeasurable
  rw [← integral_const_mul]
  exact integral_mono_ae hd hi hle

/-- Transfer a squared Frobenius rigidity estimate to the FCC operator norm and
an integrable majorant. Only agreement on the open ball is required. -/
theorem transferBallEstimate {a : Point} {t C : ℝ} {u v : Point → Point} {g : Point → ℝ}
    {D : ℝ≥0} {Q : Point →L[ℝ] Point} (hC : 0 ≤ C) (hv : LipschitzWith D v)
    (he : Set.EqOn u v (ball a t)) (hg : IntegrableOn g (ball a t))
    (hw : ∀ᵐ z ∂volume.restrict (ball a t), ∃ S : OrthogonalMap, isRotation S ∧ gradCost S u z ≤ g z)
    (hQ : Rigidity.IsRotation Q)
    (hb : (∫ z in ball a t, Rigidity.fnorm (fderiv ℝ v z - Q) ^ 2) ≤
      C * ∫ z in ball a t, Rigidity.distSO (fderiv ℝ v z) ^ 2) :
    ∃ R : OrthogonalMap, isRotation R ∧ IntegrableOn (gradCost R u) (ball a t) ∧
      (∫ z in ball a t, gradCost R u z) ≤ max 1 (3 * C) * ∫ z in ball a t, g z := by
  obtain ⟨R, hR, hRQ⟩ := bundleProperRotation hQ
  have hle : ∀ᵐ z ∂volume.restrict (ball a t),
      gradCost R u z ≤ Rigidity.fnorm (fderiv ℝ v z - Q) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [gradCost, equalBallDerivatives he hz, hRQ]
    exact pow_le_pow_left₀ (norm_nonneg _) (Rigidity.opNorm_le_fnorm _) 2
  have hi := integrableFrobeniusError (a := a) (t := t) hv hQ
  have hr : IntegrableOn (gradCost R u) (ball a t) := by
    refine Integrable.mono_nonneg hi ?_ (ae_of_all _ fun _ => sq_nonneg _) hle
    unfold gradCost
    exact (((measurable_fderiv ℝ u).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
  have hn : 0 ≤ ∫ z in ball a t, g z := by
    apply integral_nonneg_of_ae
    filter_upwards [hw] with z hz
    obtain ⟨S, _, hs⟩ := hz
    exact (sq_nonneg _).trans hs
  refine ⟨R, hR, hr, (integral_mono_ae hr hi hle).trans (hb.trans ?_)⟩
  refine (mul_le_mul_of_nonneg_left (rotationDistanceMajorant he hg hw) hC).trans ?_
  rw [← mul_assoc, mul_comm C]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hn

end Fcc
