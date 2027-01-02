/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapFreeze

@[expose] public section

/-!
# Quadratic estimate for the residual sectors
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {a : ℂ} {γ h : ℝ}
  {C L R : ℝ} {I : Set Circle}

private theorem crowded_bound (hν : ν.real univ = 2 * π) (m : ℕ)
    (ha : ‖a‖ < 1) (hh : 0 < h) (hg : h ≤ γ) (hγ : γ ≤ 1) (hI : MeasurableSet I)
    (hC : 0 < C) (hL : 0 < L) (hR : 0 < R)
    (hf : ∀ z, reference ν m a γ z ≤ comparison m C γ *
      ∑ i, assigned h (pool m a (-a)) i a (-a) z)
    (ht : (∫ z in I, tilted h (pool m a (-a)) (-a) z ∂ν) ≤ L * R) :
    (∫ z in crowded (m + 1) I, reference ν m a γ z ∂configBase ν (m + 1)) ≤
      comparison m C γ * (((m + 1 : ℕ) : ℝ) * (1 + ((m : ℝ) + 1) + L) ^ (m + 1)) * R ^ 2 := by
  let v (i : Fin (m + 1)) := assigned h (pool m a (-a)) i a (-a)
  let μ := configBase ν (m + 1)
  let E := crowded (m + 1) I
  have hc := pool_continuous m ha (opposite ha)
  have hn z := (pool_pos m ha (opposite ha) z).le
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := ν)
  have hv (i) : Integrable (v i) (μ.restrict E) :=
    (assigned_integrable hh.le (hg.trans hγ) hc.measurable hn hi ha (opposite ha) i).integrableOn
  have hj := reference_integrable ν m ha (hh.trans_le hg) hγ
  calc
    _ ≤ ∫ z in E, comparison m C γ * ∑ i, v i z ∂μ :=
      integral_mono hj.integrableOn
        ((integrable_finsetSum Finset.univ fun i _ => hv i).const_mul _) hf
    _ = comparison m C γ * ∑ i, ∫ z in E, v i z ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hv i)]
    _ ≤ comparison m C γ * ∑ _i : Fin (m + 1), R ^ 2 * (1 + ((m : ℝ) + 1) + L) ^ (m + 1) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        crowded_assigned hν m ha hh.le (hg.trans hγ) hI hL hR ht i) (comparison_pos m hC _).le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Mass where at least three labels are counted in the singleton cap. -/
def crowdedMass (ν : Measure Circle) (m : ℕ) (γ x t : ℝ) : ℝ :=
  ∫ z in crowded (m + 1) (Metric.ball (1 : Circle) t),
    balancedW ν m γ x (balancedPool m x) z ∂configBase ν (m + 1)

theorem crowdedMass_nonneg (ν : Measure Circle) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (γ t : ℝ) :
    0 ≤ crowdedMass ν m γ x t :=
  integral_nonneg fun z => mul_nonneg (exp_pos _).le
    (weight_nonneg _ _ _ (fun u => (pool_pos m (poleAt_internal hx)
      (opposite (poleAt_internal hx)) u).le) z)

theorem crowded_cost (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hh : 0 < h) (hl : h < 1 / 2) :
    ∃ C K : ℝ, 0 < C ∧ ∀ᶠ x in atTop, ∀ t ≤ (5 / 4 : ℝ), ∀ γ ∈ Icc h 1,
      crowdedMass ν m γ x t ≤ comparison m C γ * K * exp (-(2 * h) * x) := by
  obtain ⟨C, hC, hf⟩ := freeze hν hm
  obtain ⟨L, hL, ht⟩ := displaced hν m hh hl
  refine ⟨C, ((m + 1 : ℕ) : ℝ) * (1 + ((m : ℝ) + 1) + L) ^ (m + 1), hC, ?_⟩
  filter_upwards [ht, eventually_ge_atTop (0 : ℝ)] with x hx hx' t h₁ γ hγ
  have ha := poleAt_internal hx'
  have he := crowded_bound hν m ha hh hγ.1 hγ.2 measurableSet_ball hC hL (exp_pos _)
    (hf ha hh.le hγ.1) (hx t h₁)
  rw [show -(2 * h) * x = -h * x + -h * x by ring, exp_add, ← pow_two]
  exact he

end Thermal.Stability.Rate.Leading.Cap
