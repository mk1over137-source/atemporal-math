/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnData

@[expose] public section

/-!
# The original energy from the retained fit alone
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

theorem original_energy {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1) (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ)
      (E : Set (Fin (m + 1) → Circle)) (x p : ℝ),
      CircleData ν P ρ → (∫ z, ρ z • (z : ℂ) ∂ν) = 0 → deficit ν γ P ρ ≤ T →
      MeasurableSet E → (∫ y in E, P y ∂configBase ν (m + 1)) = p →
      0 ≤ x → 0 ≤ p → 2 * (m + 1 : ℝ) * p ≤ 1 / 8 →
      transportedFit ν x (retained p E P) →
      pairing ν ρ ρ ≤ x + C * (1 + p * x) := by
  have hN : 0 < (m + 1 : ℝ) := by positivity
  have hA := poolLoss_pos m
  have hK := fitCost_pos ν m
  have hR := quadraticCost_pos T hγ
  refine ⟨_, returnCost_pos hN hA hK hR, ?_⟩
  intro P ρ E x p d hz hf hE he hx hp hq h
  have hn := Nat.succ_pos m
  have ht : p ≤ 1 / 2 := by
    linarith only [hq, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp]
  obtain ⟨u, v, du, dv, hv, hr, hD⟩ := original_mixture hν hn hγ hg d hf hE he hp ht
  have hc := retained_le hn d hE he hp (by linarith only [ht]) du
  obtain ⟨w, H, a, b, α, β, dw, fit, hH, ha, hb, hα, hβ, h₁, h₂, hs⟩ := h
  have pu := profile_of_law hn du
  have pr := profile_of_law hn d
  have hu := du.mass_eq
  obtain ⟨hi, hj, hk⟩ := (fit.change (same_intensity dw du)).pool_bounds
    hν hm ha hb hH pu pr hu d.mass_eq hz hp hq hc hx hα hβ h₁ h₂ hs
  have ds := profile_continuous ν (pool_continuous m ha hb) (fun z => (pool_pos m ha hb z).le)
  push_cast at hu hv
  exact energy_from_reference pu dv ds pr hu hv (pool_mass hν m ha hb) hr hp ht hx
    hN.le hA.le hK.le hR.le hD hi hj hk
end Thermal.Stability.Rate
