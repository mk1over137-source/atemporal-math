/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCritical

@[expose] public section

/-!
# Deficit of the circular ensemble
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem relative_same {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : X → ℝ) :
    relative μ u u = 0 := by
  have h (z : X) : u z * log (u z / u z) = 0 := by
    by_cases hz : u z = 0
    · simp [hz]
    rw [div_self hz, log_one, mul_zero]
  simp only [relative, h, integral_zero]

theorem equilibrium_zero {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) (hγ : 0 < γ) :
    deficit ν γ (Sharp.P n γ) (Sharp.ρ n) = 0 := by
  have d := reference_data hν n hγ
  have hm : marginal ν n (Sharp.ρ n) = 0 :=
    (relative_uniform hn (profile_of_law hn d) d.mass_eq).symm.trans (relative_same ν (Sharp.ρ n))
  have hj : Stability.joint ν γ (Sharp.P n γ) = 0 :=
    (joint_eq_integral ν γ d.h1 d.hE d.hH).2.trans (relative_same (configBase ν n) (Sharp.P n γ))
  rw [deficit_eq ν γ hn, hj, hm]
  simp [Sharp.potential]

end Thermal.Stability.Rate
