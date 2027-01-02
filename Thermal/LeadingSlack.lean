/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEscape

@[expose] public section

/-!
# A positive deficit tolerance before changing frames
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ B ε : ℝ}

private theorem reliable_blocks_slack (hν : ν.real Set.univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1)
    (hε : 0 < ε) (hδ : ε ≤ splitModulus γ (m + 1 : ℕ)) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ ≤ threshold (m + 1) γ + ε / 4 → reliableCut ν P η →
      ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ p < B ∧ singletonBlocks ν γ P p ε := by
  obtain ⟨δ, hd, h⟩ := small_retention (threshold (m + 1) γ + ε / 4)
    (show 0 < ε / 4 by positivity)
  refine ⟨min (min B δ) (min (1 / 2) (ε / 4)), by positivity, ?_⟩
  rintro P ρ d hf ⟨k, l, I, p, u, hn, hk, hl, hI, he, hp, hq, ht, du, hw⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at ht
  have ht' := (lt_min_iff.mp (lt_min_iff.mp hw).2).2
  have hr := (retained_bounds hν (Nat.succ_pos m) hγ hg d
    (measurable_countSet _ _ hI).compl he hp hq du).1
  have hs := h p _ hp ht.2.1.le ht.1.2 (hr.trans (add_le_add_left hf _))
  have hc : 2 * γ * restrictedCost (law ν u) I ≤ ε / 2 := by
    linarith only [mul_le_mul_of_nonneg_left ht'.le hγ.le, mul_le_mul_of_nonneg_right hg.le hε.le]
  obtain ⟨hi, hbl⟩ := count_blocks hν hn hk hl hγ hg hI d he du (by linarith only [hs]) hc hδ
  exact ⟨p, hp, hq, ht.1.1, singleton_orient hn hI he du hi hbl⟩

private theorem diskSplit_with_slack (hν : ν.real Set.univ = 2 * π) (hm : 0 < m)
    (hγ : 0 < γ) (hg : γ < 1) (hB : 0 < B) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ ≤ threshold (m + 1) γ + ε → reliableCut ν P η →
      ∃ a b : ℂ, diskSplit ν P a b B := by
  obtain ⟨ε, hε, h⟩ := fitted_blocks hν hm hγ hg hB
  have hm' := splitModulus_pos hg (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity)
  have hp : 0 < B / 2 / (2 * (m + 1 : ℝ)) := by positivity
  obtain ⟨η, hη, h'⟩ := reliable_blocks_slack hν hγ hg (lt_min hε hm') (min_le_right _ _) hp
  refine ⟨min ε (splitModulus γ (m + 1 : ℕ)) / 4, η,
    div_pos (lt_min hε hm') (by norm_num), hη, ?_⟩
  intro P ρ d hf hr
  obtain ⟨p, h₀, h₁, ht, I, u, f, g, hI, he, du, df, dg, hv⟩ := h' P ρ d hf hr
  have hu := (lt_div_iff₀ (by positivity)).mp ht
  rw [mul_comm] at hu
  exact h P p h₀ h₁ hu.le ⟨I, u, f, g, hI, he, du, df, dg, (lt_min_iff.mp hv).1⟩

/-- A small fixed positive tolerance above threshold suffices for the first cut.
Estimate deficit at g but transfer the law at the actual parameter u. -/
theorem split_with_slack (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (hγ : 0 < γ) (hg : γ < 1) (he : 0 < ε) :
    ∃ e δ : ℝ, 0 < e ∧ 0 < δ ∧ ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ ≤ threshold (m + 1) γ + e →
      axisReady ν P ρ δ → ∀ u : ℝ, splitAt ν u ε P ρ := by
  have hc : 0 < 1 + 8 * (m + 1 : ℝ) := by positivity
  obtain ⟨e, η, he', hη, hk⟩ := diskSplit_with_slack hν hm hγ hg (div_pos he hc)
  obtain ⟨δ, hδ, h⟩ := reliable_of_axis (ν := ν) (Nat.succ_pos m) hη
  refine ⟨e, δ, he', hδ, ?_⟩
  intro P ρ d hf ha u
  obtain ⟨a, b, hs⟩ := hk P ρ d hf (h P ρ d ha)
  exact hs.normalize hν hm u d (mul_div_cancel₀ ε hc.ne').le

end Thermal.Stability.Rate.Leading
