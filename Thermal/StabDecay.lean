/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabEntropy

@[expose] public section

/-!
# Convergence of the original and normalised marginal modes
-/

open MeasureTheory Filter Real
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Stability

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Set

private theorem vanishes {z : ℕ → ℂ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ j, ‖z j‖ ^ 2 ≤ b j) :
    Tendsto z atTop (𝓝 0) := by
  have ht := hb.sqrt
  rw [Real.sqrt_zero] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun j => ?_) ht)
  exact (Real.sqrt_sq (norm_nonneg (z j))).symm.trans_le (Real.sqrt_le_sqrt (h j))

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : ℕ → Circle → ℝ}
    {P : ℕ → (Fin n → Circle) → ℝ}

theorem decay (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1) (hn : 0 < n)
    (d : ∀ j, CircleData ν (P j) (ρ j)) (hz : ∀ j, circleModes ν (ρ j) 0 = 0)
    {b T : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (ht : ∀ j, 0 < T j)
    (h1 : ∀ j, deficit ν γ (P j) (ρ j) ≤ b j)
    (h2 : ∀ j, deficit ν γ (P j) (ρ j) ≤ b j * T j) (k : ℕ) :
    Tendsto (fun j => circleModes ν (ρ j) k) atTop (𝓝 0) ∧
    Tendsto (fun j => circleModes ν (ρ j) k / (√(T j) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C, hc, h⟩ := mode_bound hν hγ hg hn k
  have hlim := hb.const_mul C
  rw [mul_zero] at hlim
  have h' (j) := h _ _ (d j) (hz j)
  refine ⟨vanishes hlim fun j => (h' j).trans (mul_le_mul_of_nonneg_left (h1 j) hc.le),
    vanishes hlim fun j => ?_⟩
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (ht j).le, div_le_iff₀ (ht j), mul_assoc]
  exact (h' j).trans (mul_le_mul_of_nonneg_left (h2 j) hc.le)

end Thermal.Stability
