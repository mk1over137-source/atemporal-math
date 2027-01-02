/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactIdentity

@[expose] public section

/-!
# A uniform tolerance for both groups
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ B ε : ℝ}

theorem reliable_blocks (hν : ν.real Set.univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1)
    (hε : 0 < ε) (hδ : ε ≤ splitModulus γ (m + 1 : ℕ)) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ ≤ threshold (m + 1) γ → reliableCut ν P η →
      ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ p < B ∧ singletonBlocks ν γ P p ε := by
  obtain ⟨δ, hd, h⟩ := small_retention (threshold (m + 1) γ) (half_pos hε)
  refine ⟨min (min B δ) (min (1 / 2) (ε / 4)), by positivity, ?_⟩
  rintro P ρ d hf ⟨k, l, I, p, u, hn, hk, hl, hI, he, hp, hq, ht, du, hw⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at ht
  have ht' := (lt_min_iff.mp (lt_min_iff.mp hw).2).2
  have hr := (retained_bounds hν (Nat.succ_pos m) hγ hg d
    (measurable_countSet _ _ hI).compl he hp hq du).1
  have hs := h p _ hp ht.2.1.le ht.1.2 (hr.trans (add_le_add_left hf _))
  have hc : 2 * γ * restrictedCost (law ν u) I ≤ ε / 2 := by
    linarith only [mul_le_mul_of_nonneg_left ht'.le hγ.le, mul_le_mul_of_nonneg_right hg.le hε.le]
  obtain ⟨hi, hbl⟩ := count_blocks hν hn hk hl hγ hg hI d he du hs hc hδ
  exact ⟨p, hp, hq, ht.1.1, singleton_orient hn hI he du hi hbl⟩
end Thermal.Stability.Rate
