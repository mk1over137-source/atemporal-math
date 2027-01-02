/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceIntegral

@[expose] public section

/-!
# The required comparison obtained from an arbitrary fitted cut
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {B ε : ℝ}
    {P : (Fin (m + 1) → Circle) → ℝ}

theorem diskSplit.to_firstSplit {d : ℝ} (hν : ν.real Set.univ = 2 * π)
    (hm : 0 < m) (hd : 0 < d) (hd' : d ≤ 1)
    (h : diskSplit ν P (-south d) (south d) B)
    (he : (1 + 8 * (m + 1 : ℝ)) * B ≤ ε) : firstSplit ν P d ε := by
  obtain ⟨-, -, S, q, u, hS, hx, hq, hr, du, hb⟩ := h
  have hi := du.density_integrable (Nat.succ_pos m)
  have hw := cutError_floor hν hm hd hd' hS hi
  have hq' : 0 ≤ 2 * (m + 1 : ℝ) * q := by positivity
  have hB : d / 2 ≤ B := by linarith only [hw, hb, hq']
  refine ⟨S, q, u, hS, hx, hq, hr, du, ?_⟩
  change 2 * (m + 1 : ℝ) * q + cutError ν m S u (-south d) (south d) +
    4 * (m + 1 : ℝ) * d ≤ ε
  linarith only [hb, he, mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (m + 1 : ℝ))]

theorem diskSplit.normalize {a b : ℂ} {ρ : Circle → ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (γ : ℝ)
    (d : CircleData ν P ρ) (h : diskSplit ν P a b B)
    (he : (1 + 8 * (m + 1 : ℝ)) * B ≤ ε) : splitAt ν γ ε P ρ := by
  obtain ⟨r, hr, hu, path⟩ := viaShifts.balance h.1 h.2.1
  obtain ⟨Q, w, dw, hf, g, hw⟩ := h.chain d γ (z := (-south r, south r)) path
  exact ⟨Q, w, r, dw, hf.le, g, hr, hw.to_firstSplit hν hm hr hu he⟩
end Thermal.Stability.Rate
