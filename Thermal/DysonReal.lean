/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.DysonMoments

@[expose] public section

/-!
# Dyson normalization for every nonnegative real parameter

For integer parameters we use Good's recurrence. Multiplication by the
Dirichlet moment function turns the comparison gamma ratio into a second
compact moment function. Weierstrass approximation removes the restriction
to integer powers.
-/

open MeasureTheory Real Set

noncomputable section

namespace Thermal.Dyson

/-- The integral against unnormalised Haar measure, including exponent zero. -/
def mass (ν : Measure Circle) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ z, chordProduct z ^ (2 * s) ∂Measure.pi (fun _ : Fin n => ν)

private theorem mass_moments (ν : Measure Circle) [ν.IsHaarMeasure] (n : ℕ) :
    Moments (mass ν n) := by
  have hc : Continuous (fun z : Fin n → Circle => chordProduct z ^ 2) :=
    (show Continuous (chordProduct (n := n) (X := Circle)) from continuous_finsetProd _
      fun i _ => continuous_finsetProd _ fun j _ =>
        (continuous_apply i).dist (continuous_apply j)).pow _
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine Moments.of_map (Measure.pi fun _ : Fin n => ν) _ hc.measurable (B := B)
    (ae_of_all _ fun z => ⟨sq_nonneg _, (le_abs_self _).trans (hb z (mem_univ _))⟩) ?_
  intro s _
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul (chordProduct_nonneg z) 2 s

private theorem constant_moments (ν : Measure Circle) [IsFiniteMeasure ν] (n : ℕ) :
    Moments (fun _ => ν.real univ ^ n) := by
  refine Moments.of_map (Measure.pi fun _ : Fin n => ν) (fun _ => 1) measurable_const (B := 1)
    (ae_of_all _ fun _ => ⟨zero_le_one, le_rfl⟩) ?_
  intro s _
  simp [Measure.real_def, Measure.pi_univ, ENNReal.toReal_pow]

private theorem comparison_integer (ν : Measure Circle) [ν.IsHaarMeasure] (n k : ℕ) :
    mass ν n k * (Gamma ((k : ℝ) + 1) ^ n / Gamma ((n : ℝ) * (k + 1))) =
      ν.real univ ^ n * (Gamma ((n : ℝ) * k + 1) / Gamma ((n : ℝ) * k + n)) := by
  have h : (k.factorial : ℝ) ^ n * mass ν n k = ((n * k).factorial : ℝ) * ν.real univ ^ n := by
    unfold mass
    simp_rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    exact integer_integral ν n k
  rw [Gamma_nat_eq_factorial, mul_add, mul_one, ← Nat.cast_mul, Gamma_nat_eq_factorial,
    ← mul_div_assoc, ← mul_div_assoc, mul_comm (mass ν n k), h, mul_comm (ν.real _ ^ n)]

/-- Dyson's circular integral, for any finite number of particles and any
nonnegative real parameter. The measure may have arbitrary Haar mass. -/
theorem integral (ν : Measure Circle) [ν.IsHaarMeasure] (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∫ z, chordProduct z ^ (2 * γ) ∂Measure.pi (fun _ : Fin n => ν)) =
      Gamma (1 + γ * n) / Gamma (1 + γ) ^ n * ν.real univ ^ n := by
  by_cases hn : 0 < n
  · have h := ((mass_moments ν n).mul (dirichlet_factor n hn)).ext
      ((constant_moments ν n).mul (power_chain n n hn)) (comparison_integer ν n) hγ
    have hp := Gamma_pos_of_pos (show 0 < (n : ℝ) * γ + n by positivity)
    have hq := Gamma_pos_of_pos (show 0 < γ + 1 by positivity)
    rw [mul_add, mul_one, ← mul_div_assoc, ← mul_div_assoc] at h
    have he := (div_left_inj₀ hp.ne').mp h
    rw [mul_comm γ, add_comm 1, add_comm 1 γ, div_mul_eq_mul_div, mul_comm (Gamma _)]
    exact (eq_div_iff (pow_pos hq n).ne').mpr he
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    simp [chordProduct, Measure.real_def]

end Thermal.Dyson
