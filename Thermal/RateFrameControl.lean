/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFrameTransfer

@[expose] public section

/-!
# The comparison law along a chain of common shifts
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

theorem diskSplit.chain {m : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure] {a b : ℂ} {B : ℝ}
    {P : (Fin (m + 1) → Circle) → ℝ} {ρ : Circle → ℝ} {z : ℂ × ℂ}
    (h : diskSplit ν P a b B) (d : CircleData ν P ρ) (γ : ℝ)
    (path : Relation.ReflTransGen commonShift (a, b) z) :
    ∃ (Q : (Fin (m + 1) → Circle) → ℝ) (w : Circle → ℝ), CircleData ν Q w ∧
      deficit ν γ Q w = deficit ν γ P ρ ∧ returnsFits ν P Q ∧ diskSplit ν Q z.1 z.2 B := by
  induction path with
  | refl => exact ⟨P, ρ, d, rfl, returnsFits.refl ν P, h⟩
  | tail _ step ih =>
    obtain ⟨Q, w, dw, hf, g, hs⟩ := ih
    obtain ⟨α, hα, rfl⟩ := step
    obtain ⟨dr, he⟩ := dw.move (Nat.succ_pos m) γ hα
    exact ⟨_, _, dr, he.trans hf, g.trans (returnsFits.shift hα dw.hP), hs.move dw.hP hα⟩
end Thermal.Stability.Rate
