/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyLaw

@[expose] public section

/-!
# A fixed amount of intensity at every fixed scale
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ}
  {n : ℕ} {P : (Fin n → Circle) → ℝ} {c r R γ : ℝ}

theorem local_mass_eventually (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ ≤ 1) {A : ℝ}
    {Q : ℕ → (Fin n → Circle) → ℝ} {u : ℕ → Circle → ℝ}
    (d : ∀ j, CircleData ν (Q j) (u j)) (hf : ∀ j, deficit ν γ (Q j) (u j) ≤ A)
    (hj : Tendsto (fun j => Stability.joint ν γ (Q j)) atTop atTop) (hR : 0 < R) :
    ∀ᶠ j in atTop, ∃ x : Circle, 1 / 16 < localMass ν (u j) R x := by
  obtain ⟨K, h⟩ := spread_cap hν hn hγ hg hR A
  filter_upwards [hj.eventually (eventually_gt_atTop K)] with j he
  by_contra! hb
  exact he.not_ge (h _ _ (d j) (hf j) hb)
end Thermal.Stability.Rate
