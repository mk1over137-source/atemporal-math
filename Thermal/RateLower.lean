/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSupply

@[expose] public section

/-!
# The lower bound on the actual entropy tail

Exhibit a positive gap at each sufficiently high entropy level. The
supremum is well defined by the underlying nonnegativity theorem for
the deficit. No upper rate estimate is used here.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}
  (hν : ν.real Set.univ = 2 * π)

include hν

theorem gaps_bounded (hn : 0 < n) (hγ : 0 < γ) (hg : γ < 1) (t : ℝ) :
    BddAbove (gaps ν n γ t) := by
  refine ⟨threshold n γ, ?_⟩
  rintro g ⟨P, ρ, a, _, _, rfl⟩
  exact sub_le_self _ (a.1.nonneg hν hγ hg hn)

theorem lower_bound_of_trials (hn : 0 < n) (hγ : 0 < γ) (hg : γ < 1)
    (examples : trials ν n γ) :
    ∃ c T : ℝ, 0 < c ∧ ∀ t : ℝ, T ≤ t →
      (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧
      (∃ g ∈ gaps ν n γ t, c * scale γ t ≤ g) ∧
      c * scale γ t ≤ sSup (gaps ν n γ t) := by
  obtain ⟨c, T, hc, h⟩ := lower (recovery_proved γ hγ hg) examples
  refine ⟨c, T, hc, fun t ht => ?_⟩
  have hb := gaps_bounded hν hn hγ hg t
  obtain ⟨g, hmem, hl⟩ := h t ht
  exact ⟨⟨g, hmem⟩, hb, ⟨g, hmem, hl⟩, hl.trans (le_csSup hb hmem)⟩

theorem lower_through_half (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ ≤ 1 / 2) :
    ∃ c T : ℝ, 0 < c ∧ ∀ t : ℝ, T ≤ t →
      (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧
      (∃ g ∈ gaps ν n γ t, c * scale γ t ≤ g) ∧
      c * scale γ t ≤ sSup (gaps ν n γ t) := by
  apply lower_bound_of_trials hν (by omega) hγ (by linarith)
  cases n with
  | zero => omega
  | succ m => exact trials_through_half hν (by omega) hγ hg

end Thermal.Stability.Rate
