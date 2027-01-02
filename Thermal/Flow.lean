/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Formalization assisted by Codex (OpenAI), 23 December 2026.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Dissipation along the circle flow

The data are evaluated at one positive time. The Fourier variables are
`w k = (k+1)t_{k+1}` and `q k = q_{k+1}`. The identities from differentiating the
product and taking its analytic degree are hypotheses here. The norms, the complex
cross term, the remaining squares, and the two one-sided limits are handled below.
-/

open Set Filter Topology
open scoped ComplexConjugate

namespace Thermal

/-- Exact sum of the Fourier squares, with the cross term justified by the two
square-summability assumptions. The pairing uses ordinary multiplication. -/
theorem hasSum_mode_gap {w q : ℕ → ℂ}
    (sw : Summable fun k => ‖w k‖ ^ 2) (sq : Summable fun k => ‖q k‖ ^ 2) :
    HasSum (fun k => ‖w k - conj (q k)‖ ^ 2)
      ((∑' k, ‖w k‖ ^ 2) + (∑' k, ‖q k‖ ^ 2) - 2 * ∑' k, (w k * q k).re) := by
  have cross : Summable (fun k => (w k * q k).re) := by
    refine Summable.of_norm_bounded (sw.add sq) fun k => ?_
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    nlinarith [sq_nonneg (‖w k‖ - ‖q k‖), mul_nonneg (norm_nonneg (w k)) (norm_nonneg (q k))]
  refine HasSum.congr_fun ((sw.hasSum.add sq.hasSum).sub (cross.hasSum.mul_left 2))
    (fun k => ?_)
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_conj,
    starRingEnd_self_apply]

/-- At a single time, E is the mean analytic degree, B the marginal Dirichlet
integral, R the remainder, A the mean logarithmic multiplier, and C the mean
ratio of the multiplier to the density. D is the derivative before completing
the squares. This records the analytic inputs, without asserting their existence. -/
structure FlowData (D γ : ℝ) (n : ℕ) where
  /-- Euler modes at frequencies one and higher. -/
  w : ℕ → ℂ
  /-- Power sums averaged under the tilted law. -/
  q : ℕ → ℂ
  /-- Mean analytic degree. -/
  E : ℝ
  /-- Dirichlet integral of the marginal outer function. -/
  B : ℝ
  /-- Total weighted loss in the orthogonal projections. -/
  R : ℝ
  /-- Marginal mean of the Fourier multiplier applied to the log density. -/
  A : ℝ
  /-- Marginal mean of the multiplier of the density divided by the density. -/
  C : ℝ
  sw : Summable fun k => ‖w k‖ ^ 2
  sq : Summable fun k => ‖q k‖ ^ 2
  degree : E = γ * (∑' k, ‖q k‖ ^ 2) + (1 - γ) * n * B + R
  logDeriv : E = γ * (∑' k, (w k * q k).re) + (1 - γ) * n / 2 * A
  variation : D / 2 = γ * (∑' k, ‖w k‖ ^ 2) - γ * (∑' k, (w k * q k).re) -
    (1 - γ) * n / 2 * C
  remainder : 0 ≤ R
  tangent : (A + C) / 2 ≤ B

namespace FlowData

variable {D γ : ℝ} {n : ℕ}

/-- Equation (7), with a countable sum over all positive Fourier modes. -/
theorem dissipation (d : FlowData D γ n) :
    D / 2 = γ * (∑' k, ‖d.w k - conj (d.q k)‖ ^ 2) + d.R +
      (1 - γ) * n * (d.B - (d.A + d.C) / 2) := by
  rw [(hasSum_mode_gap d.sw d.sq).tsum_eq]
  linarith only [d.variation, d.degree, d.logDeriv]

/-- Sign of the derivative for inverse temperatures in the interval [0, 2]. -/
theorem nonneg (d : FlowData D γ n) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) : 0 ≤ D := by
  have h : 0 ≤ D / 2 := by
    rw [d.dissipation]
    exact add_nonneg (add_nonneg (mul_nonneg hγ (tsum_nonneg fun _ => sq_nonneg _))
      d.remainder) (mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ') (Nat.cast_nonneg n))
      (sub_nonneg.mpr d.tangent))
  linarith

/-- When both coefficients are positive, zero dissipation forces exact matching of
each Fourier mode, zero projection error, and equality in the entropy tangent. -/
theorem eq_of_zero (d : FlowData D γ n) (hγ : 0 < γ) (hγ' : γ < 1)
    (hn : 0 < n) (hD : D = 0) :
    (∀ k, d.w k = conj (d.q k)) ∧ d.R = 0 ∧ d.B = (d.A + d.C) / 2 := by
  have hp : 0 < (1 - γ) * n := mul_pos (sub_pos.mpr hγ') (by exact_mod_cast hn)
  have hs : 0 ≤ ∑' k, ‖d.w k - conj (d.q k)‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have h₁ := mul_nonneg hγ.le hs
  have h₂ := mul_nonneg hp.le (sub_nonneg.mpr d.tangent)
  have h₃ := d.dissipation
  subst D
  rw [zero_div] at h₃
  have hz := d.remainder
  refine ⟨fun k => ?_, le_antisymm (by linarith) hz, le_antisymm ?_ d.tangent⟩
  · by_contra hne
    have hlt : 0 < ‖d.w k - conj (d.q k)‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
    have hsum := (hasSum_mode_gap d.sw d.sq).summable.le_tsum k (fun _ _ => sq_nonneg _)
    linarith only [h₃, h₂, hz, mul_pos hγ (hlt.trans_le hsum)]
  · by_contra! hlt
    linarith only [h₃, h₁, hz, mul_pos hp (sub_pos.mpr hlt)]

end FlowData

section Limits

variable {F D : ℝ → ℝ} {c : ℝ}

private theorem flow_sandwich (hderiv : ∀ s, 0 < s → HasDerivAt F (D s) s)
    (hnonneg : ∀ s, 0 < s → 0 ≤ D s) (hzero : Tendsto F (𝓝[>] 0) (𝓝 c))
    (hinfty : Tendsto F atTop (𝓝 0)) {s : ℝ} (hs : 0 < s) :
    c ≤ F s ∧ F s ≤ 0 := by
  have hmono : MonotoneOn F (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (hderiv x hx).deriv.symm ▸ hnonneg x hx
  constructor
  · apply le_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hs)] with t ht hts
    exact hmono ht hs hts.le
  · apply ge_of_tendsto hinfty
    filter_upwards [eventually_ge_atTop s] with t hst
    exact hmono hs (hs.trans_le hst) hst

/-- The boundary value at zero is bounded by the limit at infinity. -/
theorem flow_boundary_le (hderiv : ∀ s, 0 < s → HasDerivAt F (D s) s)
    (hnonneg : ∀ s, 0 < s → 0 ≤ D s) (hzero : Tendsto F (𝓝[>] 0) (𝓝 c))
    (hinfty : Tendsto F atTop (𝓝 0)) : c ≤ 0 := by
  exact le_trans (flow_sandwich hderiv hnonneg hzero hinfty zero_lt_one).1
    (flow_sandwich hderiv hnonneg hzero hinfty zero_lt_one).2

/-- Saturation at the boundary forces zero dissipation at every positive time. -/
theorem flow_boundary_eq (hderiv : ∀ s, 0 < s → HasDerivAt F (D s) s)
    (hnonneg : ∀ s, 0 < s → 0 ≤ D s) (hzero : Tendsto F (𝓝[>] 0) (𝓝 0))
    (hinfty : Tendsto F atTop (𝓝 0)) : ∀ s, 0 < s → D s = 0 := by
  intro s hs
  apply (hderiv s hs).unique
  refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hs] with t ht
  exact le_antisymm (flow_sandwich hderiv hnonneg hzero hinfty ht).2
    (flow_sandwich hderiv hnonneg hzero hinfty ht).1

end Limits

end Thermal
