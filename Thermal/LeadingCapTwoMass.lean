/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapTwo

@[expose] public section

/-!
# Limit for the surplus label below the transition
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


open Morris

variable {l m : ℕ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]

theorem added_continuous (l : ℕ) (hg : 0 < γ) : ContinuousAt (added l) γ := by
  have hc : 0 < ((l + 1 : ℕ) : ℝ) := by positivity
  unfold added
  refine ContinuousAt.div ?_ (continuousAt_const.mul (normalizer_continuous (l + 1) hg))
    (mul_pos (show 0 < ((l + 1 : ℕ) : ℝ) + 1 by positivity) (normalizer_pos (l + 1) hg)).ne'
  exact ((continuousAt_const.rpow (continuousAt_id.sub continuousAt_const)
    (Or.inl hc.ne')).mul (normalizer_continuous 2 hg)).mul (normalizer_continuous l hg)

private theorem added_formula (hν : ν.real univ = 2 * π) (l : ℕ) (hγ : 0 < γ)
    (hg : γ < 1 / 2) :
    ((l + 2).choose 2 : ℝ) * (added l γ *
      (moment ν 2 γ (-γ) (-1) * moment ν l γ γ 1)) = extra (l + 2) γ := by
  rw [← extra_coefficient ν hν hγ hg (Nat.succ_pos l) (-1) 1, Nat.succ_sub_one, added]
  ring

/-- Convergence of the two-label contribution for any sequence below the transition. -/
theorem two_limit (hν : ν.real univ = 2 * π) (hm : 0 < m) {x γ t : ℕ → ℝ} {g : ℝ}
    (hg : 0 < g) (hl : g < 1 / 2) (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Tendsto (fun k => sectorMass ν m 2 (γ k) (x k) (t k) / exp (-γ k * x k))
      atTop (𝓝 (extra (m + 1) g)) := by
  obtain _ | l := m
  · exact absurd hm (lt_irrefl _)
  have hi := integral_paired ν l (singleton_side hx ht) (heavy_side hx ht) hg hl hγ
  have hc := (added_continuous l hg).tendsto.comp hγ
  have hp := (((price_limit hx hγ).mul hc).mul hi).const_mul ((l + 2).choose 2 : ℝ)
  rw [one_mul, added_formula hν l hg hl] at hp
  refine hp.congr' ?_
  filter_upwards [hx.eventually (eventually_ge_atTop 0),
    hγ.eventually (eventually_gt_nhds hg), hγ.eventually (eventually_lt_nhds hl)]
    with k hk hk' hk''
  have he := two_integral hν l (poleAt_internal hk) hk' (by linarith)
    (measurableSet_ball (x := (1 : Circle)) (ε := t k))
  unfold sectorMass balancedW balancedPool
  unfold reference at he
  rw [he, Function.comp_apply]
  ring

end Thermal.Stability.Rate.Leading.Cap
