/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionTwo

@[expose] public section

/-!
# The cap limit for every sequence at or below the transition

In the transported frames, the singular coordinate is sampled at a moving
angular quantile. The width and the distance to the singular pole both tend
to zero, with the width negligible relative to that distance. The kernel
after the partition of unity is bounded even at simultaneous collisions.

The missing and double occupancies give equal contributions at the transition.
The proof uses neither a fixed sign nor a rate for the displacement.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

open Transition

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {x t γ : ℕ → ℝ}

private theorem transition_size (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Tendsto (fun k => capMass ν m (γ k) (x k) (t k) (balancedPool m (x k)) /
      Transition.size (γ k) (x k)) atTop (𝓝 (2 * (√(m : ℝ) / π))) := by
  have hz := zero_size hν hm hγ hx ht
  have hp := two_size hν hm hγ hx ht
  have hc := crowded_size hν hm hγ hx ht
  have h := (hz.add hp).add hc
  rw [add_zero, ← two_mul] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually (eventually_ge_atTop 0), interior hγ] with k hk hg
  rw [cap_split ν m hg.1 hg.2.le hk, add_div, add_div]

/-- Moving critical cap limit with no restriction on which side is approached. -/
theorem cap_transition (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Tendsto (fun k => capMass ν m (γ k) (x k) (t k) (balancedPool m (x k)) /
      profile (m + 1) (γ k) (x k)) atTop (𝓝 1) := by
  have hp : 0 < 2 * (√(m : ℝ) / π) := by positivity
  have h := (transition_size hν hm hγ hx ht).div (profile_size hm hγ hx) hp.ne'
  rw [div_self hp.ne'] at h
  exact h.congr' (Eventually.of_forall fun _ => div_div_div_cancel_right₀ (size_pos _ _).ne' _ _)

/-- The prescribed integral estimate, combining the two regimes. -/
theorem cap_limit (hν : ν.real univ = 2 * π) (hm : 0 < m) : capLimit ν m := by
  intro γ x t g hg hl hγ hx ht
  rcases hl.eq_or_lt with rfl | hlt
  · exact cap_transition hν hm hγ hx ht
  exact cap_below hν hm hg hlt hγ hx ht

end Thermal.Stability.Rate.Leading.Cap
