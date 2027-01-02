/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapCrowded

@[expose] public section

/-!
# Negligible mass above count two

The two-displacement bound is applied at a fixed h between g/2 and g.
It survives temperature drift from either direction at the transition.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {g : ℝ}

theorem cap_split (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ) {γ x : ℝ}
    (hγ : 0 < γ) (hg : γ ≤ 1) (hx : 0 ≤ x) (t : ℝ) :
    capMass ν m γ x t (balancedPool m x) =
      sectorMass ν m 0 γ x t + sectorMass ν m 2 γ x t + crowdedMass ν m γ x t := by
  let I := Metric.ball (1 : Circle) t
  let U := countSet (m + 1) 0 I
  let V := countSet (m + 1) 2 I
  let W := crowded (m + 1) I
  have hd : Disjoint U V := by
    rw [Set.disjoint_left]
    intro z hz hz'
    change (occupants I z).card = 0 at hz
    change (occupants I z).card = 2 at hz'
    omega
  have he : Disjoint (U ∪ V) W := by
    rw [Set.disjoint_left]
    intro z hz hz'
    change (occupants I z).card = 0 ∨ (occupants I z).card = 2 at hz
    change 3 ≤ (occupants I z).card at hz'
    omega
  have hi : Integrable (balancedW ν m γ x (balancedPool m x)) (configBase ν (m + 1)) :=
    reference_integrable ν m (poleAt_internal hx) hγ hg
  have hI : MeasurableSet I := measurableSet_ball
  rw [capMass, bad_split, setIntegral_union he (crowded_measurable _ hI)
    hi.integrableOn hi.integrableOn, setIntegral_union hd (measurable_countSet _ _ hI)
    hi.integrableOn hi.integrableOn]
  rfl

variable {γ x t : ℕ → ℝ}

theorem crowded_limit (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hl : g ≤ 1 / 2) (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Tendsto (fun k => crowdedMass ν m (γ k) (x k) (t k) / exp (-γ k * x k))
      atTop (𝓝 0) := by
  obtain ⟨h, hlo, hhi⟩ := exists_between (show g / 2 < g by linarith)
  obtain ⟨C, K, hC, hu⟩ := crowded_cost hν hm (show 0 < h by linarith) (hhi.trans_le hl)
  have hd := tendsto_exp_atBot.comp
    (Tendsto.neg_mul_atTop (show g - 2 * h < 0 by linarith) (hγ.sub_const (2 * h)) hx)
  have hs := (((comparison_continuous m hC hg.le).tendsto.comp hγ).mul_const K).mul hd
  rw [mul_zero] at hs
  refine squeeze_zero' ?_ ?_ hs
  · filter_upwards [hx.eventually (eventually_ge_atTop 0)] with k hk
    exact div_nonneg (crowdedMass_nonneg ν m hk _ _) (exp_pos _).le
  filter_upwards [hx.eventually hu, ht, hγ.eventually_const_lt hhi,
    hγ.eventually_lt_const (show g < 1 by linarith)] with k hk ht' hk' hk''
  have he := hk (t k) ht'.2 (γ k) ⟨hk'.le, hk''.le⟩
  refine (div_le_div_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [mul_div_assoc, ← exp_sub, Function.comp_apply, Function.comp_apply]
  congr 2
  ring

end Thermal.Stability.Rate.Leading.Cap
