/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PotentialSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# Integral formulas for both regularized fields
-/

open Real MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Poisson

variable {s : ℝ} {ρ : Circle → ℝ} {n : ℕ}

/-- Integrate a radial series against the density using its moments. -/
theorem convolve (ν : Measure Circle) (hi : Integrable ρ ν)
    (hs : 0 < s) (x : Circle) (u : Circle → ℝ) (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1)
    (hu : ∀ y : Circle, HasSum
      (fun k : ℕ => ((↑(exp (-s)) * (x : ℂ) * conj (y : ℂ)) ^ (k+1) * c k).re) (u y)) :
    (∫ y, ρ y * u y ∂ν) =
      ∑' k, (radialMode (circleModes ν ρ) s k * c k * (x : ℂ) ^ (k+1)).re := by
  let w (k : ℕ) := (↑(exp (-s)) * (x : ℂ)) ^ (k+1) * c k
  let z (y : Circle) := conj (y : ℂ)
  let q (k : ℕ) := ((k : ℝ) + 1) • circleModes ν ρ k
  have hw : Summable fun k => ‖w k‖ := by
    apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _
      ((summable_geometric_of_lt_one (exp_pos _).le (radius_lt hs)).mul_right (exp (-s)))
    intro k
    simp only [w, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le, mul_one, ← pow_succ]
    exact mul_le_of_le_one_right (by positivity) (hc k)
  have hq : ∀ k : ℕ, q k = ∫ y, (ρ y : ℂ) * z y ^ (k + 1) ∂ν := by
    intro k
    have h := congrArg (conj : ℂ → ℂ) (circle_moment ν ρ k)
    rw [← integral_conj] at h
    simpa [z, q, Complex.real_smul] using h
  have hu' (y : Circle) : -u y = -(∑' k, (w k * z y ^ (k+1)).re) := by
    rw [← (hu y).tsum_eq]
    congr 1
    refine tsum_congr fun k => ?_
    rw [mul_pow, mul_right_comm]
  have h := integral_of_mode_expansion hi (by unfold z; fun_prop) (fun y => by simp [z])
    hw hu' hq
  simp_rw [mul_neg, integral_neg] at h
  rw [neg_inj.mp h]
  refine tsum_congr fun k => ?_
  have he : -((k : ℝ) + 1) * s = ↑(k + 1) * -s := by push_cast; ring
  simp only [q, w, radialMode, Complex.real_smul, Complex.ofReal_mul, he, exp_natCast_mul,
    mul_pow, Complex.ofReal_pow]
  congr 1
  ring

theorem kernel_integrable (ν : Measure Circle) (hi : Integrable ρ ν)
    (hs : 0 < s) (x : Circle) :
    Integrable (fun y => ρ y * kernel s x y) ν := by
  have hp : Continuous (fun y : Circle => (x, y)) := by fun_prop
  have h := (kernel_continuous hs).comp hp
  change Continuous (kernel s x) at h
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact hi.mul_bdd h.aestronglyMeasurable (ae_of_all _ fun y => hC y (Set.mem_univ y))

theorem p_integral (ν : Measure Circle) (hi : Integrable ρ ν) (hn : 0 < n)
    (hmass : ∫ x, ρ x ∂ν = n) (hs : 0 < s) (x : Circle) :
    p n (circleModes ν ρ) s x = (∫ y, ρ y * kernel s x y ∂ν) / n := by
  have h := convolve ν hi hs x (fun y => (kernel s x y - 1) / 2) (fun _ => 1)
    (fun _ => (norm_one (α := ℂ)).le) (fun y => by simpa using kernel_hasSum hs x y)
  simp only [mul_one, ← mul_div_assoc, mul_sub] at h
  rw [integral_div, integral_sub (kernel_integrable ν hi hs x) hi, hmass] at h
  rw [p, ite_eq_left hs, ← h]
  have h' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem p_positive (ν : Measure Circle) (h0 : ∀ x, 0 ≤ ρ x) (hn : 0 < n)
    (hmass : ∫ x, ρ x ∂ν = n) (hs : 0 < s) (x : Circle) :
    0 < p n (circleModes ν ρ) s x := by
  have hm : 0 < ∫ x, ρ x ∂ν := hmass.symm ▸ Nat.cast_pos.mpr hn
  have hi := Integrable.of_integral_ne_zero hm.ne'
  rw [p_integral ν hi hn hmass hs x]
  refine div_pos ((integral_pos_iff_support_of_nonneg
    (fun y => mul_nonneg (h0 y) (kernel_pos hs x y).le) (kernel_integrable ν hi hs x)).mpr ?_)
    (Nat.cast_pos.mpr hn)
  refine lt_of_lt_of_le ((integral_pos_iff_support_of_nonneg h0 hi).mp hm) (measure_mono ?_)
  exact fun y hy => mul_ne_zero hy (kernel_pos hs x y).ne'

end Thermal.Poisson
