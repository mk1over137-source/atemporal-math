/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.PotentialBound

@[expose] public section

/-!
# Finite initial Fourier cost from entropy

The argument begins with a geometric bound at strictly positive time, so
no finite Fourier cost is required for the initial pairing. Finite sums
then pass to the boundary under the uniform potential bound.
-/

open MeasureTheory Filter Topology Real
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Poisson

variable {ν : Measure Circle} {ρ : Circle → ℝ} {s : ℝ}

private theorem coefficient_bound (ν : Measure Circle) (ρ : Circle → ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * ‖circleModes ν ρ k‖ ≤ ∫ x, ‖ρ x‖ ∂ν := by
  have h := norm_integral_le_integral_norm (μ := ν)
    (fun x => (ρ x : ℂ) * (x : ℂ) ^ (k + 1))
  rw [← circle_moment] at h
  simpa only [norm_smul, Complex.norm_conj, Real.norm_eq_abs ((k : ℝ) + 1),
    abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1), norm_mul, norm_pow,
    Circle.norm_coe, one_pow, mul_one, Complex.norm_real] using h

private theorem summable_damped (ν : Measure Circle) (ρ : Circle → ℝ) (hs : 0 < s) :
    Summable fun k => ‖abelMode (circleModes ν ρ) s k‖ := by
  have h := (summable_geometric_of_lt_one (exp_pos _).le (radius_lt hs)).mul_right (exp (-s))
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_
    (h.mul_right (∫ x, ‖ρ x‖ ∂ν))
  intro k
  rw [abelMode, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← pow_succ,
    ← exp_natCast_mul, show ↑(k + 1) * -s = -((k : ℝ) + 1) * s by push_cast; ring]
  exact mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
      (coefficient_bound ν ρ k)) (exp_pos _).le

private theorem cost_pair (t : ℕ → ℂ) (s : ℝ) (k : ℕ) :
    (abelMode t s k * (((k : ℝ) + 1) • conj (t k))).re =
      ((k : ℝ) + 1) * ‖t k‖ ^ 2 * exp (-((k : ℝ) + 1) * s) := by
  rw [abelMode, smul_mul_assoc, mul_smul_comm, Complex.mul_conj]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_eq_norm_sq]
  ring

private theorem partial_cost (hi : Integrable ρ ν) (hs : 0 < s) (u : Finset ℕ) :
    ∑ k ∈ u, ((k : ℝ) + 1) * ‖circleModes ν ρ k‖ ^ 2 * exp (-((k : ℝ) + 1) * s) ≤
      ∫ x, ρ x * V (circleModes ν ρ) s x ∂ν := by
  have h := integral_of_mode_expansion (U := fun x => -V (circleModes ν ρ) s x) hi
    Circle.measurable_coe Circle.norm_coe (summable_damped ν ρ hs)
    (fun x => by rw [V, ite_eq_left hs]) (circle_moment ν ρ)
  simp_rw [mul_neg, integral_neg, cost_pair] at h
  rw [neg_inj.mp h]
  refine Summable.sum_le_tsum _ (fun _ _ => by positivity) ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_damped ν ρ hs).mul_right (∫ x, ‖ρ x‖ ∂ν))
  intro k
  apply le_trans _ (mul_le_mul_of_nonneg_left (coefficient_bound ν ρ k) (norm_nonneg _))
  rw [abelMode, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact le_of_eq (by ring)

/-- Every finite-entropy density on the circle has finite Dirichlet cost. -/
theorem finite [ν.IsHaarMeasure] (hi : Integrable ρ ν) (h0 : ∀ y, 0 ≤ ρ y)
    (he : Integrable (fun y => ρ y * log (ρ y)) ν) :
    Summable fun k : ℕ => ((k : ℝ) + 1) * ‖circleModes ν ρ k‖ ^ 2 := by
  obtain ⟨A, hA, -⟩ := V_bounded hi h0 he
  refine summable_of_sum_le (c := ∫ x, ‖ρ x‖ * A ∂ν) (fun k => by positivity) fun u => ?_
  let f (k : ℕ) (s : ℝ) := ((k : ℝ) + 1) * ‖circleModes ν ρ k‖ ^ 2 * exp (-((k : ℝ) + 1) * s)
  have hl (k : ℕ) (_ : k ∈ u) : Tendsto (f k) (𝓝[>] 0)
      (𝓝 (((k : ℝ) + 1) * ‖circleModes ν ρ k‖ ^ 2)) := by
    have h : Continuous (f k) := by unfold f; fun_prop
    simpa [f] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply le_of_tendsto (tendsto_finsetSum u hl)
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine (partial_cost hi hs u).trans ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const A) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (V _ _ _)]
  exact mul_le_mul_of_nonneg_left (hA s x) (norm_nonneg _)

end Thermal.Poisson
