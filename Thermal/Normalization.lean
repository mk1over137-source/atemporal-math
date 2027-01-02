/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.FlowPartition
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Changing from Haar probability to angle measure

The density uses the constant C in the dual bound. Its total mass being one
for C equal to the Dyson cost is a separate integral evaluation.
-/

open MeasureTheory Real

noncomputable section

namespace Thermal

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- The reference density relative to ordinary product angle measure. -/
def ensemble (ν : Measure X) (Δ : (Fin n → X) → ℝ) (γ C : ℝ) : Measure (Fin n → X) :=
  (Measure.pi fun _ : Fin n => ν).withDensity fun x =>
    ENNReal.ofReal (exp (-C) / ((2 * π) ^ (1 - γ)) ^ n * Δ x ^ (2 * γ))

/-- The normalizing factor of the Gibbs product follows from the density formula. -/
theorem partition_scale {ν : Measure X} {Δ : (Fin n → X) → ℝ}
    {s γ C : ℝ} {V p : ℝ → X → ℝ} (hm : Measurable fun x => Δ x ^ (2 * γ))
    (hd : ∀ x, 0 ≤ Δ x) (hp : ∀ x, 0 < p s x) :
    partition (ensemble ν Δ γ C) γ V p s =
      exp (-C) * ∫ x, Δ x ^ (2 * γ) *
        ∏ i, exp (2 * γ * V s (x i)) * (p s (x i) / (2 * π)) ^ (1 - γ)
          ∂Measure.pi (fun _ : Fin n => ν) := by
  let c := exp (-C) / ((2 * π) ^ (1 - γ)) ^ n
  have h : Measurable (fun x => c * Δ x ^ (2 * γ)) := hm.const_mul _
  have h0 (x : Fin n → X) : 0 ≤ c * Δ x ^ (2 * γ) := by
    exact mul_nonneg (by unfold c; positivity) (rpow_nonneg (hd x) _)
  unfold partition ensemble
  rw [integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (h0 x), smul_eq_mul, tilt_eq_prod γ V hp x]
  simp_rw [Real.div_rpow (hp _).le two_pi_pos.le, ← mul_div_assoc, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold c
  ring

end Thermal
