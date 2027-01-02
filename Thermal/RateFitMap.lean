/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationMain

@[expose] public section

/-!
# Poisson profiles under a common disk shift

The same shift is applied to both profiles, with its full Jacobian.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {α a : ℂ}

theorem poissonP_move (hα : ‖α‖ < 1) (ha : ‖a‖ < 1) (N : ℝ) :
    movedDensity hα (fun z => N * poissonP a z) = fun z => N * poissonP (pole α a) z := by
  funext z
  have hv : ‖-α‖ < 1 := by rwa [norm_neg]
  let w := shift hv z
  have h : shift hα w = z := by simpa [w] using shift_left hv z
  rw [← h]
  apply mul_left_cancel₀ (K_pos hα w).ne'
  rw [pull_density, poissonP, poissonP, ← kernel_shift hα ha w]
  ring

theorem pole_self (α : ℂ) : pole α α = 0 := by simp [pole]

end Thermal.Stability.Rate
