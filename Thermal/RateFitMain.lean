/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitIntegral

@[expose] public section

/-!
# A global fitted entropy bound fails

For two or more particles the centred lower examples rule out
removing the deficit restriction. The law can defeat all poles at once.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ c : ℝ}

theorem no_global_fit (hν : ν.real Set.univ = 2 * π) (hn : 2 ≤ n)
    (hγ : 0 < γ) (hg : γ < 1) (hc : 0 < c) :
    ∃ (P : (Fin n → Circle) → ℝ) (u : Circle → ℝ), admissible ν P u ∧
      deficit ν γ P u < threshold n γ ∧
      ∀ a : ℂ, ‖a‖ < 1 → threshold n γ < c * relative ν u (fun z => n * poissonP a z) := by
  obtain ⟨P, u, d, hf, hm⟩ := marginal_unbounded hν hn hγ hg (threshold n γ / c)
  have hn' : 0 < n := by omega
  refine ⟨P, u, d, hf, fun a ha => ?_⟩
  have h := hm.trans_le (centred_minimizes hn' ha (profile_of_law hn' d.1) d.1.mass_eq d.2)
  rw [mul_comm c]
  exact (div_lt_iff₀ hc).mp h

end Thermal.Stability.Rate
