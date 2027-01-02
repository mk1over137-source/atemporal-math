/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCenterScale

@[expose] public section

/-!
# A sparse annulus between two positive masses
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ A α ε : ℝ}

theorem annulus_eventually (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ ≤ 1)
    {P : ℕ → (Fin n → Circle) → ℝ} {ρ : ℕ → Circle → ℝ}
    (d : ∀ j, admissible ν (P j) (ρ j)) (hf : ∀ j, deficit ν γ (P j) (ρ j) ≤ A)
    (hj : Tendsto (fun j => Stability.joint ν γ (P j)) atTop atTop)
    (ha : 0 < α) (ha' : α ≤ 1) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∃ (x : Circle) (R : ℝ), 0 < R ∧ R ≤ 1 / 2 ∧
      1 / 16 < localMass ν (ρ j) (α ^ 2 * R) x ∧
      (n : ℝ) / 4 ≤ (n : ℝ) - localMass ν (ρ j) R x ∧
      localMass ν (ρ j) R x - localMass ν (ρ j) (α ^ 2 * R) x < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) / ε)
  have hR : 0 < (α ^ 2) ^ N / 2 := by positivity
  filter_upwards [local_mass_eventually hν hn hγ hg (fun j => (d j).1) hf hj hR]
    with j h
  obtain ⟨x, hx⟩ := h
  have hm := centered_outside hn (d j) x (R := 1 / 2) le_rfl
  have hu : localMass ν (ρ j) (1 / 2) x < N * ε := by
    linarith only [hm, (div_lt_iff₀ he).mp hN, Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨R, h₀, h₁, hl, hs⟩ := small_annulus (f := fun r => localMass ν (ρ j) r x)
    (sq_pos_of_pos ha) (pow_le_one₀ ha.le ha') hu (le_trans (by norm_num) hx.le)
  have hi := (d j).1.density_integrable hn
  exact ⟨x, R, h₀, h₁, hx.trans_le (small_local_mass hi (d j).1.h0 hl x),
    centered_outside hn (d j) x h₁, hs⟩
end Thermal.Stability.Rate
