/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapSides

@[expose] public section

/-!
# The singular block below the transition

Both exceptional counts have one block with an inverse power. Dominate
it on the whole fixed integration space by taking a strictly larger
exponent which is still below the threshold for integrability.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

/-- The singular contribution after separating its scalar prefactor. -/
def singular (n : ℕ) (a : ℂ) (I : Set Circle) (c γ : ℝ) : (Fin n → Circle) → ℝ :=
  (allowed n a I).indicator fun z => Sharp.P n γ z * ∏ i, factor a c γ (z i)

variable {a : ℂ} {I : Set Circle} {c γ : ℝ}

theorem singular_measurable (n : ℕ) (ha : ‖a‖ < 1) (hI : MeasurableSet I)
    (hc : 0 ≤ c) (hγ : 0 ≤ γ) : Measurable (singular n a I c γ) := by
  apply Measurable.indicator _ (allowed_measurable n a hI)
  exact (Sharp.P_continuous n hγ).measurable.mul (Finset.measurable_fun_prod _
    fun i _ => (factor_continuous ha hc γ).measurable.comp (measurable_pi_apply i))

theorem singular_nonneg (n : ℕ) (ha : ‖a‖ < 1) (I : Set Circle)
    (hc : 0 ≤ c) (γ : ℝ) (z : Fin n → Circle) : 0 ≤ singular n a I c γ z :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (Sharp.P_nonneg _ _ _)
    (Finset.prod_nonneg fun _ _ => (factor_pos ha hc γ _).le)) z

variable {a : ℕ → ℂ} {I : ℕ → Set Circle} {p : Circle} {n : ℕ} {γ : ℕ → ℝ} {g : ℝ}

theorem singular_tendsto (hs : Side a I p) (c : ℝ) (hg : 0 < g)
    (hγ : Tendsto γ atTop (𝓝 g)) {z : Fin n → Circle} (hz : ∀ i, z i ≠ p) :
    Tendsto (fun k => singular n (a k) (I k) c (γ k) z) atTop
      (𝓝 (Sharp.P n g z * ∏ i, dist (z i) p ^ (2 * -g))) := by
  have hp := tendsto_finsetProd (f := fun i k => factor (a k) c (γ k) (z i))
    (a := fun i => dist (z i) p ^ (2 * -g)) Finset.univ
    (fun i _ => factor_tendsto hs.tends hs.inside (hz i) c hγ)
  refine ((sharp_tendsto hg hγ z).mul hp).congr' ?_
  filter_upwards [hs.eventually_allowed hz] with k hk
  rw [singular, Set.indicator_of_mem hk]

variable (ν : Measure Circle) [ν.IsHaarMeasure]

theorem singular_majorant (n : ℕ) (hs : Side a I p) (hc : 0 ≤ c)
    (hg : 0 < g) (hl : g < 1 / 2) (hγ : Tendsto γ atTop (𝓝 g)) :
    ∃ B : (Fin n → Circle) → ℝ, Integrable B (configBase ν n) ∧
      ∀ᶠ k in atTop, ∀ᵐ z ∂configBase ν n, ‖singular n (a k) (I k) c (γ k) z‖ ≤ B z := by
  obtain ⟨b, hb, hb'⟩ := exists_between hl
  obtain ⟨C, hC, hC'⟩ := sharp_bound n hg hl hγ
  let K := 16 * (1 + c * 64)
  refine ⟨_, (chord_product_integrable ν n p (neg_lt_neg hb')).const_mul (C * K ^ n), ?_⟩
  filter_upwards [hs.inside, hs.aligned, hs.away, hC', hγ.eventually (eventually_gt_nhds hg),
    hγ.eventually (eventually_lt_nhds hb)] with k hi hr hz hQ hk hk'
  filter_upwards [avoid_pole ν n p] with z hp
  rw [Real.norm_eq_abs, abs_of_nonneg (singular_nonneg n hi _ hc _ z), singular]
  by_cases h : z ∈ allowed n (a k) (I k)
  · have hu := product_bound hi hr hc hk.le hk'.le hb'.le hp (fun i => hz _ (h i))
    rw [Set.indicator_of_mem h, mul_assoc C]
    exact mul_le_mul (hQ z) hu (Finset.prod_nonneg fun _ _ => (factor_pos hi hc _ _).le) hC.le
  · rw [Set.indicator_of_notMem h]
    have hk₀ : 0 < K := by unfold K; positivity
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => rpow_nonneg dist_nonneg _)

/-- The integral converges at any moving cutoff satisfying the side conditions. -/
theorem integral_singular (n : ℕ) (hs : Side a I p) (hc : 0 ≤ c)
    (hg : 0 < g) (hl : g < 1 / 2) (hγ : Tendsto γ atTop (𝓝 g)) :
    Tendsto (fun k => ∫ z, singular n (a k) (I k) c (γ k) z ∂configBase ν n)
      atTop (𝓝 (Morris.moment ν n g (-g) p)) := by
  obtain ⟨B, hB, hbound⟩ := singular_majorant ν n hs hc hg hl hγ
  refine tendsto_integral_filter_of_dominated_convergence B ?_ hbound hB ?_
  · filter_upwards [hs.inside, hγ.eventually (eventually_gt_nhds hg)] with k hi hk
    exact (singular_measurable n hi (hs.measurable k) hc hk.le).aestronglyMeasurable
  · exact (avoid_pole ν n p).mono fun _ hz => singular_tendsto hs c hg hγ hz

end Thermal.Stability.Rate.Leading.Cap
