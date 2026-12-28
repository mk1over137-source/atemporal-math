module

public import FccRigidInput
public import FccAlignment
public import FccConstruction
public import FccUniformChart
public import FccCubic
public import FccDefect
public import FccCrystallization
public import FccMatch

/-! P20 and P27. The same ball rigidity estimate controls uniform
position fits and the strain-dependent long-bond defect. -/

public section

open MeasureTheory Metric

namespace Fcc

/-- Apply rigidity to the integrable cell majorant and then use disjoint
edge neighbourhoods to estimate the discrete squared differences. -/
theorem strainOfRigidity (hf : geometricRigidity) : bondStrainClaim := by
  obtain ⟨K, hk, h⟩ := hf
  apply bondStrainOfGradient
  intro B hB
  obtain ⟨a, C, ha, hc, hm⟩ := defectEstimate B hB
  have hk' := zero_lt_one.trans_le hk
  refine ⟨a, K * C, ha, by positivity, ?_⟩
  intro α T hα hs X x u hx hu r hr ht
  obtain ⟨g, hi, hg, he⟩ := hm α T hα hs X x u hx hu r hr ht
  have hsub : ball (0 : Point) (4 * r) ⊆ ball 0 (6 * T) :=
    ball_subset_ball (by linarith)
  obtain ⟨R, hR, hh, hb⟩ := h 0 (4 * r) u g (by linarith)
    (piecesOnBall hu.2.1 hsub) hi he
  exact ⟨R, hR, hh, hb.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg hk'.le)⟩

private theorem constructionFit (hf : geometricRigidity) (hp : ballPoincare)
    (C : ℝ) (hc : 0 < C) :
    ∃ D : ℝ, C ≤ D ∧ ∀ (α T : ℝ) (X : Finset Point) (u : Point → Point),
      0 < α → 10 ≤ T → construction α T C X u → squareFit T (D * α) u := by
  obtain ⟨K, hk, h⟩ := hf
  obtain ⟨J, hj, h'⟩ := hp
  have hjk : 1 ≤ J * K := one_le_mul_of_one_le_of_one_le hj hk
  refine ⟨J * K * C, le_mul_of_one_le_left hc.le hjk, ?_⟩
  intro α T X u hα _ hu a t ht hs
  have hfin := piecesOnBall hu hs
  obtain ⟨R, hR, hi, hb⟩ := h a t u (fun _ => (C * α) ^ 2) ht hfin
    (integrableOn_const measure_ball_lt_top.ne) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hu.2.2.2.2.2] with z hz
      obtain ⟨S, hS, hm⟩ := hz.2
      exact ⟨S, hS, pow_le_pow_left₀ (norm_nonneg _) hm 2⟩)
  obtain ⟨hint, he, hest⟩ := h' a t u R ht hfin hi
  refine ⟨hint, R, hR, he, ?_⟩
  have hm : 0 < volume.real (ball a t) :=
    ENNReal.toReal_pos (measure_ball_pos volume a ht).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hm]
  refine hest.trans ((mul_le_mul_of_nonneg_left hb
    (mul_nonneg (zero_le_one.trans hj) (sq_nonneg _))).trans ?_)
  rw [setIntegral_const, smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_right (show J * K ≤ (J * K) ^ 2 by nlinarith)
    (show 0 ≤ volume.real (ball a t) * (C * α * t) ^ 2 by positivity)
  linarith only [hh]

/-- A rooted patch estimate plus the two continuum inequalities suffice
for charts at every clean scale. -/
theorem chartsOfRigidity (hd : degreeClaim) (hp : patchClaim)
    (hf : geometricRigidity) (hb : ballPoincare) : chartClaim :=
  chartOfSquareFit hd (constructionOfTransport (transportOfPatch hp)) (constructionFit hf hb)

/-- Separate the qualitative packing match from quantitative rigidity. -/
theorem mainOfRigidity
    (hk : ∀ S : Finset Point, (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → S.card ≤ 12)
    (hp : rawPatchClaim) (hu : upgradeClaim)
    (hf : geometricRigidity) (hb : ballPoincare) : mainClaim := by
  have hd := degreeOfKissing hk
  have hm := patchOfMatching hd hp hu
  exact mainOfGeometry hd hm (chartsOfRigidity hd hm hf hb) (strainOfRigidity hf)

end Fcc
