/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateExponent

@[expose] public section

/-!
# Profile factors under a fixed assignment

Separate one-coordinate functions so the exceptional mass can later be
estimated by integration under a product measure.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {a b : ℂ} {s : Circle → ℝ}

/-- One-coordinate reference with a common profile. -/
def tilted (γ : ℝ) (s : Circle → ℝ) (a : ℂ) (z : Circle) : ℝ :=
  poissonP a z ^ γ * s z ^ (1 - γ)

theorem tilted_nonneg (γ : ℝ) (hs : ∀ z, 0 ≤ s z) (ha : ‖a‖ < 1) (z : Circle) :
    0 ≤ tilted γ s a z :=
  mul_nonneg (rpow_nonneg (poissonP_pos ha z).le _) (rpow_nonneg (hs z) _)

/-- Joint reference for a distinguished label, with no pair interaction. -/
def assigned (γ : ℝ) (s : Circle → ℝ) (i : Fin n) (a b : ℂ) (x : Fin n → Circle) : ℝ :=
  ∏ j, tilted γ s (labelled i a b j) (x j)

theorem assigned_nonneg (γ : ℝ) (hs : ∀ z, 0 ≤ s z) (i : Fin n)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (x : Fin n → Circle) :
    0 ≤ assigned γ s i a b x :=
  Finset.prod_nonneg fun _ _ => tilted_nonneg γ hs (labelled_inside ha hb _ _) _

theorem assigned_eq (γ : ℝ) (s : Circle → ℝ) (i : Fin n)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (x : Fin n → Circle) :
    assigned γ s i a b x = independent i a b x ^ γ * ∏ j, s (x j) ^ (1 - γ) := by
  unfold assigned tilted independent
  rw [Finset.prod_mul_distrib, prod_power _ (fun j =>
    (poissonP_pos (labelled_inside ha hb i j) (x j)).le)]

end Thermal.Stability.Rate
