/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingUpper
public import Thermal.LeadingLower
public import Thermal.LeadingMoving
public import Thermal.LeadingTransfer
public import Thermal.LeadingFixed

@[expose] public section

/-!
# The leading coefficient, uniform equivalent and moving critical window
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- All three normalizations, with explicit compact ranges. -/
theorem leading_term (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) :
    (∀ (N : ℕ) (a b : ℝ), 0 < a → b < 1 → compactLimit ν N a b) ∧
    (∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 → fixedLimit ν n γ) ∧
    (∀ n : ℕ, 2 ≤ n → movingLimit ν n) := by
  have h (N : ℕ) (a b : ℝ) (ha : 0 < a) (hb : b < 1) : compactLimit ν N a b :=
    from_width ν hν N a b ha hb
      (fun n hn _ => upper_input ν hν n hn a b ha hb)
      (fun n hn _ => trial_input ν hν n hn a b ha hb)
  refine ⟨h, ?_, ?_⟩
  · exact fun n γ hn hγ hg => fixed_of_compact ν n hn γ hγ hg (h n γ γ hγ hg)
  · exact fun n hn => moving_of_compact ν n hn (h n _ _ (by norm_num) (by norm_num))

end Thermal.Stability.Rate.Leading
