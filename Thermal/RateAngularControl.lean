/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularMoment

@[expose] public section

/-!
# From two cap masses to a balanced comparison
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

/-- Expected counts on both sides of every central cut stay positive. -/
def axisMassGap (ν : Measure Circle) (n : ℕ) (v : Circle → ℝ) : Prop :=
  ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 5 / 4 → 1 / 16 ≤ localMass ν v t 1 ∧
    localMass ν v t 1 ≤ (n : ℝ) - 1 / 16

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {P : (Fin (m + 1) → Circle) → ℝ} {ρ : Circle → ℝ} {α R ε : ℝ}

theorem axis_of_annulus (d : CircleData ν P ρ) (γ : ℝ) (x : Circle)
    (ha : 0 < α) (hb : α ≤ 1 / 8) (hr : 0 < R) (hs : R ≤ 1 / 2)
    (hi : 1 / 16 < localMass ν ρ (α ^ 2 * R) x)
    (ho : ((m + 1 : ℕ) : ℝ) / 4 ≤ ((m + 1 : ℕ) : ℝ) - localMass ν ρ R x)
    (he : localMass ν ρ R x - localMass ν ρ (α ^ 2 * R) x < ε) :
    ∃ Q v, CircleData ν Q v ∧ deficit ν γ Q v = deficit ν γ P ρ ∧ returnsFits ν P Q ∧
      axisMoment ν v < 16 * α ^ 2 * ((m + 1 : ℕ) : ℝ) + 4 * ε ∧ axisMassGap ν (m + 1) v := by
  obtain ⟨T, ht, hc⟩ := cap_action x ha hb hr hs
  obtain ⟨Q, v, dv, hv, hf, hu⟩ := ht.2 d γ
  have hj := d.density_integrable (Nat.succ_pos m)
  refine ⟨_, _, dv, hv, hf, ?_, ?_⟩
  · have h := hc.moment ha hb hr ht.1 hj d.h0 hu
    rw [d.mass_eq] at h
    linarith only [h, he]
  · intro t hl hh
    obtain ⟨hn, hx⟩ := hc.mass hb ht.1 hj d.h0 hu hl hh
    rw [d.mass_eq] at hn hx
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
    constructor <;> linarith only [hi, ho, hn, hx, hm]
end Thermal.Stability.Rate
