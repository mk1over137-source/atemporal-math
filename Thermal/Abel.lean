/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Evolution
public import Thermal.GibbsBoundary

@[expose] public section

/-!
# Boundary energy from the regularised potential

At time s the integral of the regularised potential against the original
density has one radial factor. It is the quadratic Fourier cost at s/2.
-/

open MeasureTheory Filter Topology Real
open scoped ComplexConjugate

noncomputable section

namespace Thermal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {ρ U : X → ℝ}
  {z : X → ℂ} {t : ℕ → ℂ} {s : ℝ}

/-- Analytic coefficients of the potential at positive time. -/
def abelMode (t : ℕ → ℂ) (s : ℝ) (k : ℕ) : ℂ :=
  exp (-((k : ℝ) + 1) * s) • t k

theorem summable_abelMode (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) : Summable fun k => ‖abelMode t s k‖ := by
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _ (summable_norm_radialMode ht hs)
  intro k
  have he : radialMode t s k = ((k : ℝ) + 1) • abelMode t s k := by
    rw [radialMode, abelMode, mul_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
  exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem abel_pair (t : ℕ → ℂ) (s : ℝ) (k : ℕ) :
    (abelMode t s k * (((k : ℝ) + 1) • conj (t k))).re =
      ((k : ℝ) + 1) * ‖t k‖ ^ 2 * exp (-2 * ((k : ℝ) + 1) * (s / 2)) := by
  rw [show -2 * ((k : ℝ) + 1) * (s / 2) = -((k : ℝ) + 1) * s by ring]
  rw [abelMode, smul_mul_assoc, mul_smul_comm, Complex.mul_conj]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_eq_norm_sq]
  ring

/-- The moment convention here is the conjugate of the positive coefficient
convention for t, with the factor k+1 coming from the logarithmic kernel. -/
theorem abel_integral (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (hr : Integrable ρ ν) (hz : Measurable z) (hu : ∀ x, ‖z x‖ = 1)
    (hex : ∀ x, U x = ∑' k : ℕ, (abelMode t s k * z x ^ (k + 1)).re)
    (hq : ∀ k : ℕ, ((k : ℝ) + 1) • conj (t k) =
      ∫ x, (ρ x : ℂ) * z x ^ (k + 1) ∂ν) :
    (∫ x, ρ x * U x ∂ν) = fourierCost t (s / 2) := by
  have h := integral_of_mode_expansion (U := fun x => -U x) hr hz hu
    (summable_abelMode ht hs) (fun x => congrArg Neg.neg (hex x)) hq
  simp_rw [mul_neg, integral_neg, abel_pair] at h
  exact neg_inj.mp h

/-- Recover the Fourier energy formula at the boundary by dominated convergence.
The upper bound is already part of the Gibbs approximation hypotheses. -/
theorem abel_energy {n : ℕ} {γ C L : ℝ} {Δ : (Fin n → X) → ℝ} {V p : ℝ → X → ℝ}
    {ref : Measure (Fin n → X)} (bd : BoundaryInputs ν ref γ Δ ρ U V p C)
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2)
    (hz : Measurable z) (hu : ∀ x, ‖z x‖ = 1) (hl : ∀ s, 0 < s → ∀ x, L ≤ V s x)
    (hex : ∀ s, 0 < s → ∀ x, V s x = ∑' k : ℕ, (abelMode t s k * z x ^ (k + 1)).re)
    (hq : ∀ k : ℕ, ((k : ℝ) + 1) • conj (t k) =
      ∫ x, (ρ x : ℂ) * z x ^ (k + 1) ∂ν) :
    (∫ y, ρ y * U y ∂ν) = ∑' k : ℕ, ((k : ℝ) + 1) * ‖t k‖ ^ 2 := by
  obtain ⟨A, hA, -⟩ := bd.potentialBound
  have hlim : Tendsto (fun s => ∫ x, ρ x * V s x ∂ν) (𝓝[>] 0) (𝓝 (∫ x, ρ x * U x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖ρ x‖ * (|L| + |A|))
      (Eventually.of_forall fun s => (bd.density.mul (bd.approximant s)).aestronglyMeasurable)
      ?_ (bd.finite.norm.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, Real.norm_eq_abs (V s x)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr
        ⟨by linarith [hl s hs x, neg_le_abs L, abs_nonneg A],
          by linarith [hA s x, le_abs_self A, abs_nonneg L]⟩) (norm_nonneg _)
    · filter_upwards [bd.potentialLimit] with x hx using hx.const_mul (ρ x)
  have hhalf : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_id (x := (0 : ℝ))) (s := Set.Ioi 0)).div_const 2
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact half_pos (show 0 < s from hs)
  apply tendsto_nhds_unique hlim
  refine ((tendsto_fourierCost_zero ht).comp hhalf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using
    (abel_integral ht hs bd.finite hz hu (hex s hs) hq).symm

end Thermal
