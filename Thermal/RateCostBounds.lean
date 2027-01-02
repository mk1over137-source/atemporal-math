/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateConstants

@[expose] public section

/-!
# Uniform cost from one opposite moment

Combine a scalar moment bound with d ≤ v. The constant is positive and
works regardless of the location of the error.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [IsFiniteMeasure ν] {b : ℂ} {γ K d w M v : ℝ} {e : Circle → ℝ}

theorem missMajorant_cost (hν : ν.real Set.univ = 2 * π) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hk : 0 ≤ K) (hd : 0 < d) (hw : 0 ≤ w) (hb : ‖b‖ < 1)
    (hi : Integrable e ν) (he : (∫ z, e z ∂ν) ≤ w)
    (hM : 0 ≤ M) (hv : d ≤ v) (hm : poleMass ν d γ b ≤ M * v) :
    (∫ z, missMajorant γ K d w b e z ∂ν) ≤
      wrongCost γ K M * (v + d ^ γ * w ^ (1 - γ)) := by
  let B := v + d ^ γ * w ^ (1 - γ)
  have hs : v ≤ B := le_add_of_nonneg_right (by positivity)
  have hp : poleMass ν d γ b ≤ M * B := hm.trans (mul_le_mul_of_nonneg_left hs hM)
  refine (missMajorant_integral hν γ hk hd hw hb hi he).trans ?_
  rw [wrongCost, mul_assoc (K ^ γ), add_mul, mul_assoc (K ^ (1 - γ)), mul_comm (remainderCost K)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hp (by positivity))
    (mul_le_mul_of_nonneg_right (rescale_le hγ hg hd hw hv) (remainderCost_pos hk).le))
    (by positivity)

end Thermal.Stability.Rate
