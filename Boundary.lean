/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReduction

@[expose] public section

/-!
# Boundary checks for the tail definitions
-/

open MeasureTheory Real

noncomputable section

namespace Thermal.Stability.Rate

example : charge (1/2) 1 1 1 (width 1) 0 0 0 := by
  have hw : 0 < width 1 := exp_pos _
  simp only [charge, le_refl, zero_mul, mul_zero, one_mul,
    add_zero, lt_self_iff_false, false_implies, true_and]
  unfold scale
  rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  positivity

example {γ c C x g H p : ℝ} (hp : 0 < p) : ¬charge γ c C x g H p 0 := by
  exact fun h => (lt_irrefl (0 : ℝ)) (h.2.2.2.1 hp)

example (ν : Measure Circle) (n : ℕ) (γ t : ℝ) : 0 ∉ gaps ν n γ t := by
  rintro ⟨_, _, _, _, h, _⟩
  exact (lt_irrefl (0 : ℝ)) h

example {n : ℕ} (ν : Measure Circle) (ρ : Circle → ℝ) :
    ¬admissible (n := n) ν (fun _ => 0) ρ := by
  intro h
  have bad := h.1.h1
  simp at bad

example (ν : Measure Circle) (n : ℕ) (γ s t : ℝ) (h : s ≤ t) :
    gaps ν n γ t ⊆ gaps ν n γ s := by
  rintro g ⟨P, ρ, ok, hk, hg, he⟩
  exact ⟨P, ρ, ok, h.trans hk, hg, he⟩

end Thermal.Stability.Rate
