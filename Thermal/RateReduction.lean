/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateStatement

@[expose] public section

/-!
# From the upper and lower estimates to the supremum
-/

open MeasureTheory

noncomputable section

namespace Thermal.Stability.Rate

/-- Pointwise upper control on each sufficiently late tail. -/
theorem upper {ν : Measure Circle} {n : ℕ} {γ : ℝ}
    (ha : absorption γ) (hw : transfer γ) (hc : cuts ν n γ) :
    ∃ B T : ℝ, 0 < B ∧ ∀ t : ℝ, T ≤ t → ∀ g ∈ gaps ν n γ t, g ≤ B * scale γ t := by
  obtain ⟨c, C, T, cpos, Cpos, obtainCut⟩ := hc
  obtain ⟨R, Rpos, spend⟩ := ha c C cpos Cpos
  obtain ⟨B, Bpos, shift⟩ := hw C R Cpos Rpos
  refine ⟨R * B, max T 1, mul_pos Rpos Bpos, ?_⟩
  rintro t ht g ⟨P, ρ, data, hk, hg, rfl⟩
  obtain ⟨x, H, p, Z, hx, budget, ret⟩ :=
    obtainCut P ρ data ((le_max_left _ _).trans (ht.trans hk)) (sub_pos.mp hg)
  obtain ⟨paid, rare⟩ := spend x _ H p Z hx hg budget
  have bound := shift x p t hx budget.2.1 rare ((le_max_right _ _).trans ht) (hk.trans ret)
  rw [mul_assoc]
  exact paid.trans (mul_le_mul_of_nonneg_left bound Rpos.le)

/-- A witness, with the strict sign needed to belong to the tail. -/
theorem lower {ν : Measure Circle} {n : ℕ} {γ : ℝ}
    (hr : recovery γ) (he : trials ν n γ) :
    ∃ b T : ℝ, 0 < b ∧ ∀ t : ℝ, T ≤ t → ∃ g ∈ gaps ν n γ t, b * scale γ t ≤ g := by
  obtain ⟨c, C, T, cpos, Cpos, exampleAt⟩ := he
  obtain ⟨b, T', bpos, gain⟩ := hr c C cpos Cpos
  refine ⟨b, max T T', bpos, ?_⟩
  intro t ht
  obtain ⟨h, h'⟩ := max_le_iff.mp ht
  obtain ⟨P, ρ, data, hk, hm⟩ := exampleAt (t + C) (h.trans (le_add_of_nonneg_right Cpos.le))
  rw [add_sub_cancel_right] at hk
  obtain ⟨pos, enough⟩ := gain t _ h' hm
  exact ⟨_, ⟨P, ρ, data, hk, pos, rfl⟩, enough⟩

/-- This implication does not assert any of its five inputs. -/
theorem assemble {ν : Measure Circle} {n : ℕ} {γ : ℝ}
    (ha : absorption γ) (hw : transfer γ) (hr : recovery γ)
    (hc : cuts ν n γ) (he : trials ν n γ) : sharpOrder ν n γ := by
  obtain ⟨B, T, Bpos, high⟩ := upper ha hw hc
  obtain ⟨b, S, bpos, low⟩ := lower hr he
  refine ⟨b, B, max S T, bpos, Bpos, ?_⟩
  intro t ht
  obtain ⟨hs, ht'⟩ := max_le_iff.mp ht
  obtain ⟨g, hg, hlow⟩ := low t hs
  have ne : (gaps ν n γ t).Nonempty := ⟨g, hg⟩
  have bd : BddAbove (gaps ν n γ t) := ⟨_, fun _ hm => high t ht' _ hm⟩
  exact ⟨ne, bd, hlow.trans (le_csSup bd hg), csSup_le ne (high t ht')⟩

/-- The original target follows if the five estimates hold on their stated domains. -/
theorem reduceEndpoint
    (ha : ∀ γ : ℝ, 0 < γ → γ < 1 → absorption γ)
    (hw : ∀ γ : ℝ, 0 < γ → γ < 1 → transfer γ)
    (hr : ∀ γ : ℝ, 0 < γ → γ < 1 → recovery γ)
    (hc : ∀ (ν : Measure Circle) [ν.IsHaarMeasure], ν.real Set.univ = 2 * Real.pi →
      ∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 → cuts ν n γ)
    (he : ∀ (ν : Measure Circle) [ν.IsHaarMeasure], ν.real Set.univ = 2 * Real.pi →
      ∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 → trials ν n γ) :
    endpoint := by
  intro ν inst mass n γ hn hγ hγ'
  exact assemble (ha _ hγ hγ') (hw _ hγ hγ') (hr _ hγ hγ')
    (hc ν mass n γ hn hγ hγ') (he ν mass n γ hn hγ hγ')

end Thermal.Stability.Rate
