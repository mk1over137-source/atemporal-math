/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapTwoMass
public import Thermal.LeadingCapResidual
public import Thermal.LeadingTrialSlope

@[expose] public section

/-!
# The cap limit strictly below the transition

Both exceptional counts survive. Every other count different from one
has at least two displaced labels and disappears after normalization.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


variable {ν : Measure Circle} [ν.IsHaarMeasure] {m n : ℕ} {γ x t : ℕ → ℝ} {g : ℝ}

theorem below_unscaled (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hl : g < 1 / 2) (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Tendsto (fun k => capMass ν m (γ k) (x k) (t k) (balancedPool m (x k)) /
      exp (-γ k * x k)) atTop (𝓝 (missing (m + 1) g + extra (m + 1) g)) := by
  have hz := zero_limit hν hm hg hl hγ hx ht
  have he := two_limit hν hm hg hl hγ hx ht
  have hc := crowded_limit hν hm hg hl.le hγ hx ht
  have ht' := (hz.add he).add hc
  rw [add_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [hx.eventually (eventually_ge_atTop 0), hγ.eventually_const_lt hg,
    hγ.eventually_lt_const hl] with k hk hu hv
  rw [cap_split ν m hu (by linarith) hk, add_div, add_div]

theorem below_profile (hn : 2 ≤ n) (hg : 0 < g) (hl : g < 1 / 2) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => profile n (γ k) (x k) / exp (-γ k * x k))
      atTop (𝓝 (missing n g + extra n g)) := by
  have hd := tendsto_exp_atBot.comp
    (Tendsto.neg_mul_atTop (sub_neg.mpr hl) (hγ.sub_const (1 / 2)) hx)
  have hc := (cap_coefficient_continuous hn hg.le hl).tendsto.comp hγ
  have hu := hc.mul (hd.const_sub 1)
  rw [sub_zero, mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [hγ.eventually_lt_const hl] with k hk
  rw [profile, ite_eq_left hk, mul_div_assoc, sub_div, div_self (exp_pos _).ne', width,
    ← Real.exp_sub, Function.comp_apply, Function.comp_apply]
  congr 3
  ring

/-- The strict subcritical part of the moving cap limit. -/
theorem cap_below (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hg : 0 < g) (hl : g < 1 / 2) (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Tendsto (fun k => capMass ν m (γ k) (x k) (t k) (balancedPool m (x k)) /
      profile (m + 1) (γ k) (x k)) atTop (𝓝 1) := by
  have hn : 2 ≤ m + 1 := by omega
  have hp := add_pos (missing_pos hn hg.le hl) (extra_pos hn hg.le hl)
  have hs := (below_unscaled hν hm hg hl hγ hx ht).div (below_profile hn hg hl hγ hx) hp.ne'
  rw [div_self hp.ne'] at hs
  exact hs.congr' (Eventually.of_forall fun k =>
    div_div_div_cancel_right₀ (exp_pos (-γ k * x k)).ne' _ _)

end Thermal.Stability.Rate.Leading.Cap
