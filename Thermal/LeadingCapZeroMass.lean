/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapZero

@[expose] public section

/-!
# The missing-singleton limit for a moving temperature and cutoff
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

open Morris

variable {n m : ℕ} {a : ℂ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]

private theorem zero_iff (ha : ‖a‖ < 1) (I : Set Circle) (x : Fin n → Circle) :
    shifts ha x ∈ countSet n 0 I ↔ x ∈ allowed n a Iᶜ := by
  change (occupants I (shifts ha x)).card = 0 ↔ ∀ i, move a (x i) ∈ Iᶜ
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_occupants, move_eq ha, mem_compl_iff, shifts, Function.comp_apply]

theorem zero_integral (hν : ν.real univ = 2 * π) (ha : ‖a‖ < 1)
    (hm : 0 < m) (hγ : 0 < γ) {I : Set Circle} (hI : MeasurableSet I) :
    (∫ z in countSet (m + 1) 0 I, reference ν m a γ z ∂configBase ν (m + 1)) =
      price a γ * absent m γ *
        ∫ y, singular (m + 1) a Iᶜ (m : ℝ)⁻¹ γ y ∂configBase ν (m + 1) := by
  have he := measurable_countSet (m + 1) 0 hI
  rw [← integral_indicator he, configBase, (configuration ν ha).integral
    ((reference_measurable ν m ha hγ).indicator he), ← integral_const_mul]
  let _ := Weighted.haar_nullSingleton ν
  refine integral_congr_ae ?_
  filter_upwards [distinct_ae ν] with x hx
  by_cases h : x ∈ allowed (m + 1) a Iᶜ
  · rw [Set.indicator_of_mem ((zero_iff ha I x).mpr h), singular, Set.indicator_of_mem h,
      zero_pull hν ha hm hγ hx]
  · rw [Set.indicator_of_notMem (mt (zero_iff ha I x).mp h), singular, Set.indicator_of_notMem h,
      mul_zero, mul_zero]

theorem price_width {x : ℝ} (hx : 0 ≤ x) (γ : ℝ) :
    price (poleAt x) γ / exp (-γ * x) = adjust (poleAt x) ^ (2 * γ) := by
  rw [price, poleAt_norm hx, sub_sub_cancel, width, Real.rpow_def_of_pos (exp_pos _), log_exp,
    show -x / 2 * (2 * γ) = -γ * x by ring, mul_div_cancel_left₀ _ (exp_pos _).ne']

theorem price_limit {x γ : ℕ → ℝ} {g : ℝ} (hx : Tendsto x atTop atTop)
    (hγ : Tendsto γ atTop (𝓝 g)) :
    Tendsto (fun k => price (poleAt (x k)) (γ k) / exp (-γ k * x k)) atTop (𝓝 1) := by
  have ha : Tendsto (fun k => poleAt (x k)) atTop (𝓝 (conj ((1 : Circle) : ℂ))) := by
    simpa only [Circle.coe_one, map_one] using pole_tendsto hx
  have he := (adjust_tendsto ha).rpow (hγ.const_mul 2) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at he
  exact he.congr' ((hx.eventually (eventually_ge_atTop 0)).mono fun k hk =>
    (price_width hk (γ k)).symm)

theorem absent_continuous (hm : 0 < m) (hg : 0 < γ) : ContinuousAt (absent m) γ := by
  have hc : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold absent
  refine ContinuousAt.div ?_ (continuousAt_const.mul (normalizer_continuous m hg))
    (mul_pos (show 0 < (m : ℝ) + 1 by positivity) (normalizer_pos m hg)).ne'
  exact (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id)
    (Or.inl hc.ne')).mul (normalizer_continuous (m + 1) hg)

/-- Mass on a single prescribed count, including the threshold prefactor. -/
def sectorMass (ν : Measure Circle) (m k : ℕ) (γ x t : ℝ) : ℝ :=
  ∫ z in countSet (m + 1) k (Metric.ball (1 : Circle) t),
    balancedW ν m γ x (balancedPool m x) z ∂configBase ν (m + 1)

/-- Convergence of the zero-count contribution for any sequence below the transition. -/
theorem zero_limit (hν : ν.real univ = 2 * π) (hm : 0 < m) {x γ t : ℕ → ℝ} {g : ℝ}
    (hg : 0 < g) (hl : g < 1 / 2) (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Tendsto (fun k => sectorMass ν m 0 (γ k) (x k) (t k) / exp (-γ k * x k))
      atTop (𝓝 (missing (m + 1) g)) := by
  have hi := integral_singular ν (m + 1) (heavy_side hx ht)
    (show 0 ≤ (m : ℝ)⁻¹ by positivity) hg hl hγ
  have hc := (absent_continuous hm hg).tendsto.comp hγ
  have hp := ((price_limit hx hγ).mul hc).mul hi
  rw [one_mul, show absent m g * moment ν (m + 1) g (-g) 1 = missing (m + 1) g from
    missing_coefficient ν hν hg hl m 1] at hp
  refine hp.congr' ?_
  filter_upwards [hx.eventually (eventually_ge_atTop 0),
    hγ.eventually (eventually_gt_nhds hg)] with k hk hk'
  have he := zero_integral hν (poleAt_internal hk) hm hk'
    (measurableSet_ball (x := (1 : Circle)) (ε := t k))
  unfold sectorMass balancedW balancedPool
  unfold reference at he
  rw [he, Function.comp_apply]
  ring

end Thermal.Stability.Rate.Leading.Cap
