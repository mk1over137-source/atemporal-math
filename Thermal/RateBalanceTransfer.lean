/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBalanceModel

@[expose] public section

/-!
# Retained estimates including probability zero
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {n : ℕ} {γ p : ℝ} {P : (Fin n → Circle) → ℝ}
    {u v ρ : Circle → ℝ} {E : Set (Fin n → Circle)}

variable [ν.IsHaarMeasure]

theorem retained_bounds (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (d : CircleData ν P ρ) (hm : MeasurableSet E)
    (he : (∫ x in E, P x ∂configBase ν n) = p) (hp : 0 ≤ p) (hq : p < 1)
    (du : CircleData ν (retained p E P) u) :
    (1 - p) * deficit ν γ (retained p E P) u ≤ deficit ν γ P ρ + binEntropy p ∧
    (∫ z, |u z - ρ z| ∂ν) ≤ 2 * n * p := by
  refine ⟨?_, retention_distance (du.density_integrable hn) (d.density_integrable hn)
    du.h0 du.mass_eq d.mass_eq hp (retained_le hn d hm he hp hq du)⟩
  rcases hp.eq_or_lt with h | h
  · rw [retained, ite_eq_left h.symm] at du ⊢
    rw [← h]
    rw [deficit_intensity γ P (same_intensity du d)]
    simp
  rw [retained, ite_eq_right h.ne'] at du ⊢
  exact retained_deficit hν hn hγ hg d hm he h hq du

end Thermal.Stability.Rate
