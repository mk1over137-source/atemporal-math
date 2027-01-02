/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateRelativeShift

@[expose] public section

/-!
# Failure of tail decay without centering
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}

/-- In the same strict deficit range, omitting centering makes the threshold
gap attain its largest possible value at every entropy cutoff. -/
theorem uncentred_max (hν : ν.real Set.univ = 2 * π) (hn : 2 ≤ n)
    (hγ : 0 < γ) (hg : γ < 1) (t : ℝ) :
    IsGreatest {g : ℝ | ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ ∧ t ≤ (∫ x, P x * log (P x / Sharp.P n γ x) ∂configBase ν n) ∧
      deficit ν γ P ρ < threshold n γ ∧ g = threshold n γ - deficit ν γ P ρ}
      (threshold n γ) := by
  have hn' : 0 < n := by omega
  constructor
  · obtain ⟨P, ρ, d, hf, hk, -⟩ :=
      prescribed_joint hν hn' hγ hg (show 0 < max 1 t from lt_max_of_lt_left one_pos)
    have he := (joint_eq_integral ν γ d.h1 d.hE d.hH).2
    refine ⟨P, ρ, d, (le_max_right 1 t).trans_eq (hk.symm.trans he), ?_, ?_⟩
    · rw [hf]
      exact threshold_pos hγ hg hn
    rw [hf, sub_zero]
  rintro g ⟨P, ρ, d, -, -, rfl⟩
  exact sub_le_self _ (d.nonneg hν hγ hg hn')

end Thermal.Stability.Rate
