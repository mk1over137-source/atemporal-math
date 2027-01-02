/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEventData

@[expose] public section

/-!
# The event estimate from fitted data

Choose a single constant before choosing the depth, cut or law.
No positivity of the deficit coefficient is used in this conversion.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}

theorem event_of_fit (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hγ : 0 ≤ γ)
    (hg : γ ≤ 1) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ L ≤ C ∧ ∀ᶠ x in atTop, ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 →
      let E := badCount (m + 1) (Metric.ball (1 : Circle) t)
      ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ), CircleData ν P ρ →
      ∀ p : ℝ, (∫ y in E, P y ∂Measure.pi (fun _ => ν)) = p → p < 1 →
      ∀ c H : ℝ, 0 ≤ H → H ≤ 1 → mainFit ν γ c L x H p P ρ E →
        eventData ν γ c C x H p P ρ E := by
  obtain ⟨B, hB, hb⟩ := conditional_cap hν m hγ hg
  let C := max L (max (fitCost ν m) B)
  have hl : L ≤ C := le_max_left _ _
  have hk : fitCost ν m ≤ C := le_max_of_le_right (le_max_left _ _)
  have hc : B ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, hB.trans_le hc, hl, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with x hx hx'
  intro t ht ht' E P ρ d p he hp c H hH hH' hw
  have hd : 0 < width x := exp_pos _
  rcases hw with ⟨hz, h⟩ | ⟨hz, h⟩
  · exact Or.inl ⟨hz, h.trans (by gcongr)⟩
  refine Or.inr ⟨hz, ?_⟩
  intro u du
  obtain ⟨hh, a, b, ha, hb, h₁, h₂, hfit⟩ := h u du
  have hs := profile_continuous ν (pool_continuous m ha hb) (fun z => (pool_pos m ha hb z).le)
  refine ⟨hh.trans (by gcongr), pool m a b, hs, by simpa using pool_mass hν m ha hb,
    (hfit.potential hν hm ha hb hH').mono fun _ h => h.trans hk, ?_⟩
  have hr := (hfit.entropy hm ha hb (profile_of_law (Nat.succ_pos _) du)).trans
    (le_mul_of_one_le_left hH (show 1 ≤ ((m + 1 : ℕ) : ℝ) by simp))
  refine (hx t ht ht' P ρ d p he hz hp u du a b ha hb h₁ h₂ H hH hr).trans ?_
  have hscale := scale_positive γ hx'
  exact mul_le_mul_of_nonneg_right hc (by positivity)
end Thermal.Stability.Rate
