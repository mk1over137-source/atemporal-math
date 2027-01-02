/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularLaw

@[expose] public section

/-!
# An intensity bound outside a ball from centering
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} {n : ℕ} {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ}

theorem weighted_point_int (hi : Integrable ρ ν) :
    Integrable (fun z => ρ z • (z : ℂ)) ν := by
  have hc : Continuous (fun z : Circle => (z : ℂ)) := by fun_prop
  exact hi.smul_bdd 1 hc.aestronglyMeasurable (ae_of_all _ fun z => (Circle.norm_coe z).le)

theorem centered_chord (hn : 0 < n) (d : admissible ν P ρ) (x : Circle) :
    (n : ℝ) ≤ ∫ z, ‖ρ z • (x : ℂ) - ρ z • (z : ℂ)‖ ∂ν := by
  have hi := d.1.density_integrable hn
  have hj := weighted_point_int hi
  have h := norm_integral_le_integral_norm (μ := ν)
    (fun z => ρ z • (x : ℂ) - ρ z • (z : ℂ))
  rw [integral_sub (hi.smul_const _) hj, d.2, sub_zero, integral_smul_const, d.1.mass_eq,
    norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact h

theorem centered_outside (hn : 0 < n) (d : admissible ν P ρ) (x : Circle)
    {R : ℝ} (hr : R ≤ 1 / 2) :
    (n : ℝ) / 4 ≤ (n : ℝ) - localMass ν ρ R x := by
  have hi := d.1.density_integrable hn
  have hj := weighted_point_int hi
  have hl := local_integrable hi R x
  have hm : (n : ℝ) ≤ ∫ z, 2 * ρ z - 3 / 2 * (if dist x z < R then ρ z else 0) ∂ν := by
    refine (centered_chord hn d x).trans (integral_mono
      ((hi.smul_const (x : ℂ)).sub hj).norm ((hi.const_mul 2).sub (hl.const_mul _)) ?_)
    intro z
    change ‖ρ z • (x : ℂ) - ρ z • (z : ℂ)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (d.1.h0 z), ← dist_eq_norm]
    change ρ z * dist x z ≤ 2 * ρ z - 3 / 2 * (if dist x z < R then ρ z else 0)
    split
    · next h => linarith only [mul_le_mul_of_nonneg_left (h.le.trans hr) (d.1.h0 z)]
    · linarith only [mul_le_mul_of_nonneg_left (chord_le_two x z) (d.1.h0 z)]
  rw [integral_sub (hi.const_mul 2) (hl.const_mul (3 / 2)), integral_const_mul,
    d.1.mass_eq, integral_const_mul] at hm
  unfold localMass
  linarith only [hm, Nat.cast_nonneg (α := ℝ) n]
end Thermal.Stability.Rate
