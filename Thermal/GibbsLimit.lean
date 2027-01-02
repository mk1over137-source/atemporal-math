/-
Authors: Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
AI-assisted proof development and formalisation by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Boundary limits for a bounded tilt times a fractional density power

The proof truncates the difference by a fixed integrable function. The excess
is controlled by the L¹ error of the density. This also handles exponent zero.
-/

open MeasureTheory Filter Real Topology

namespace Thermal

variable {X ι : Type*} [MeasurableSpace X] {ν : Measure X} {l : Filter ι}
  [l.IsCountablyGenerated]

private theorem tendsto_integral_of_error {d e : ι → X → ℝ} {b : X → ℝ}
    (hd : ∀ i, Measurable (d i)) (hb : Measurable b) (hbi : Integrable b ν)
    (hd0 : ∀ i x, 0 ≤ d i x) (hb0 : ∀ x, 0 ≤ b x)
    (he : ∀ i, Integrable (e i) ν) (he0 : ∀ i x, 0 ≤ e i x)
    (hdom : ∀ i x, d i x ≤ b x + e i x)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun i ↦ d i x) l (𝓝 0))
    (het : Tendsto (fun i ↦ ∫ x, e i x ∂ν) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, d i x ∂ν) l (𝓝 0) := by
  let m := fun i x ↦ min (d i x) (b x)
  have hm (i) : Measurable (m i) := (hd i).min hb
  have hbnd (i) : ∀ᵐ x ∂ν, ‖m i x‖ ≤ b x := by
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hd0 i x) (hb0 x))]
    exact min_le_right _ _
  have hi (i) := hbi.mono' (hm i).aestronglyMeasurable (hbnd i)
  have hmt : Tendsto (fun i ↦ ∫ x, m i x ∂ν) l (𝓝 0) := by
    have hu : ∀ᵐ x ∂ν, Tendsto (fun i ↦ m i x) l (𝓝 0) := by
      filter_upwards [ht] with x hx
      simpa only [min_eq_left (hb0 x)] using hx.min (tendsto_const_nhds (x := b x))
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun i ↦ (hm i).aestronglyMeasurable)
      (Eventually.of_forall hbnd) hbi hu
  have hsum := hmt.add het
  rw [add_zero] at hsum
  refine squeeze_zero (fun i ↦ integral_nonneg (hd0 i)) ?_ hsum
  intro i
  have hdi : Integrable (d i) ν := by
    refine (hbi.add (he i)).mono' (hd i).aestronglyMeasurable ?_
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hd0 i x)]
      exact hdom i x
  rw [← integral_add (hi i) (he i)]
  apply integral_mono hdi ((hi i).add (he i))
  intro x
  change d i x ≤ min (d i x) (b x) + e i x
  rw [← min_add_add_right]
  exact le_min (le_add_of_nonneg_right (he0 i x)) (hdom i x)

private theorem bound_power {δ t p C : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hp : 0 ≤ p) (ht : |t| ≤ C) : |t * p ^ δ| ≤ C * (1 + p) := by
  rw [abs_mul, abs_of_nonneg (rpow_nonneg hp δ)]
  refine mul_le_mul ht ?_ (rpow_nonneg hp δ) ((abs_nonneg _).trans ht)
  rcases le_total p 1 with h | h
  · exact (rpow_le_one hp h hδ).trans (le_add_of_nonneg_right hp)
  · exact (rpow_le_self_of_one_le h hδ').trans (le_add_of_nonneg_left zero_le_one)

variable [IsFiniteMeasure ν]

/-- Each individual one-coordinate factor is integrable on a finite base space. -/
theorem integrable_tilt_power {δ C : ℝ} {p t : X → ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hp : ∀ x, 0 ≤ p x) (ht : ∀ x, |t x| ≤ C) (hpi : Integrable p ν)
    (hpm : Measurable p) (htm : Measurable t) :
    Integrable (fun x ↦ t x * p x ^ δ) ν := by
  refine (((integrable_const (μ := ν) (1 : ℝ)).add hpi).const_mul C).mono'
    (htm.mul (hpm.pow_const δ)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (bound_power hδ hδ' (hp x) (ht x))

/-- Bounded, a.e. convergent tilts preserve L¹ convergence of fractional powers
when the nonnegative input densities converge both a.e. and in L¹. -/
theorem tendsto_tilt_power {δ C : ℝ} {p t : ι → X → ℝ} {q u : X → ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hp : ∀ i x, 0 ≤ p i x) (hq : ∀ x, 0 ≤ q x)
    (ht : ∀ i x, |t i x| ≤ C) (hu : ∀ x, |u x| ≤ C)
    (hpm : ∀ i, Measurable (p i)) (htm : ∀ i, Measurable (t i))
    (hqm : Measurable q) (hum : Measurable u)
    (hpi : ∀ i, Integrable (p i) ν) (hqi : Integrable q ν)
    (hpa : ∀ᵐ x ∂ν, Tendsto (fun i ↦ p i x) l (𝓝 (q x)))
    (hta : ∀ᵐ x ∂ν, Tendsto (fun i ↦ t i x) l (𝓝 (u x)))
    (htend : Tendsto (fun i ↦ ∫ x, |p i x - q x| ∂ν) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, |t i x * p i x ^ δ - u x * q x ^ δ| ∂ν) l (𝓝 0) := by
  let b x := (2 * C) * (1 + q x)
  let e i x := C * |p i x - q x|
  have hc (x) := (abs_nonneg _).trans (hu x)
  have he : Tendsto (fun i ↦ ∫ x, e i x ∂ν) l (𝓝 0) := by
    unfold e
    simp only [integral_const_mul]
    simpa only [mul_zero] using htend.const_mul C
  refine tendsto_integral_of_error (b := b)
    (fun i ↦ continuous_abs.measurable.comp (((htm i).mul ((hpm i).pow_const δ)).sub
      (hum.mul (hqm.pow_const δ))))
    (measurable_const.mul (measurable_const.add hqm))
    (((integrable_const (μ := ν) (1 : ℝ)).add hqi).const_mul _)
    (fun _ _ ↦ abs_nonneg _) (fun x ↦ mul_nonneg (mul_nonneg (by norm_num) (hc x))
      (add_nonneg zero_le_one (hq x)))
    (fun i ↦ ((hpi i).sub' hqi).abs.const_mul C)
    (fun _ x ↦ mul_nonneg (hc x) (abs_nonneg _)) ?_ ?_ he
  · intro i x
    refine (abs_sub _ _).trans ?_
    apply (add_le_add (bound_power hδ hδ' (hp i x) (ht i x))
      (bound_power hδ hδ' (hq x) (hu x))).trans
    unfold b
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (p i x - q x)) (hc x)]
  · filter_upwards [hpa, hta] with x ha ha'
    simpa only [sub_self, abs_zero] using
      ((ha'.mul (ha.rpow_const (Or.inr hδ))).sub_const (u x * q x ^ δ)).abs

end Thermal
