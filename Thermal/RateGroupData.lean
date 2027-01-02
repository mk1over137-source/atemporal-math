/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGroupIdentity

@[expose] public section

/-!
# The information retained by a pair of fits

Only a decomposition of the measured intensity is required. The
upper bound H is on the sum of the two relative integrals.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

/-- Two fitted components in the current frame. Interiority and the
geometric displacement tests are supplied separately. -/
def pairFit (ν : Measure Circle) (m : ℕ) (u : Circle → ℝ) (a b : ℂ) (H : ℝ) : Prop :=
  ∃ f g : Circle → ℝ, Profile ν f ∧ Profile ν g ∧ (∫ z, f z ∂ν) = 1 ∧
    (∫ z, g z ∂ν) = m ∧ (∀ᵐ z ∂ν, u z = f z + g z) ∧
    relative ν f (poissonP a) + relative ν g (fun z => m * poissonP b z) ≤ H

/-- The signed potential bound when the sum of the relative entropies
is at most one. -/
def fitCost (ν : Measure Circle) (m : ℕ) : ℝ :=
  4 + 4 * ((m : ℝ) + 1) + 4 * (((m : ℝ) + 1) / (2 * π)) * chordMass ν

theorem fitCost_pos (ν : Measure Circle) (m : ℕ) : 0 < fitCost ν m := by
  have h : 0 ≤ chordMass ν := chordMass_nonneg
  unfold fitCost
  positivity

variable {ν : Measure Circle} {m : ℕ} {u : Circle → ℝ} {a b : ℂ} {H : ℝ}

theorem pairFit.entropy (h : pairFit ν m u a b H) (hm : 0 < m) (ha : ‖a‖ < 1)
    (hb : ‖b‖ < 1) (d : Profile ν u) : relative ν u (pool m a b) ≤ H := by
  obtain ⟨_, _, f, g, -, -, he, hh⟩ := h
  have hr : Continuous (fun z => m * poissonP b z) :=
    continuous_const.mul (poissonP_continuous hb)
  rw [show pool m a b = fun z => poissonP a z + m * poissonP b z from funext (pool_eq _ _ _)]
  exact (relative_join d f g he (poissonP_continuous ha) (poissonP_pos ha)
    hr (fun z => mul_pos (Nat.cast_pos.mpr hm) (poissonP_pos hb z))).trans hh

end Thermal.Stability.Rate
