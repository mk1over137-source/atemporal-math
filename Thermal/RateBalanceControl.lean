/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceShift

@[expose] public section

/-!
# A qualitative fitted cut in the original frame suffices
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem reachesSplit_of_disk {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (h : ∀ (P : ℕ → (Fin (m + 1) → Circle) → ℝ) (ρ : ℕ → Circle → ℝ),
      (∀ j, admissible ν (P j) (ρ j)) →
      Tendsto (fun j => Stability.joint ν γ (P j)) atTop atTop →
      (∀ j, deficit ν γ (P j) (ρ j) < threshold (m + 1) γ) →
      ∀ B : ℝ, 0 < B → ∃ (j : ℕ) (a b : ℂ), diskSplit ν (P j) a b B) :
    reachesSplit ν m γ := by
  intro P ρ d hj hf ε he
  have hc : 0 < 1 + 8 * (m + 1 : ℝ) := by positivity
  obtain ⟨j, a, b, hs⟩ := h P ρ d hj hf _ (div_pos he hc)
  exact ⟨j, hs.normalize hν hm γ (d j).1 (mul_div_cancel₀ ε hc.ne').le⟩
end Thermal.Stability.Rate
