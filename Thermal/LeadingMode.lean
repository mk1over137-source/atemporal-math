/-
Copyright (c) 2026–2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingModeRate

@[expose] public section

/-!
# Mode control with moving temperature
-/

open scoped ComplexConjugate
open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Poisson
variable {n : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure] {a b : ℝ}

/-- A common coefficient before the centred deficit for each fixed mode. -/
theorem mode_bound_compact (hν : ν.real univ = 2 * π) (ha : 0 < a) (hb : b < 1)
    (hn : 0 < n) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc a b, ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → circleModes ν ρ 0 = 0 →
      ‖circleModes ν ρ k‖^2 ≤ C * deficit ν γ P ρ := by
  obtain ⟨C, hC, h⟩ := mode_rate_compact hν ha hb hn k
  refine ⟨C, hC, ?_⟩
  intro γ hiγ P ρ d hz
  have hγ := ha.trans_le hiγ.1
  have hg := hiγ.2.trans_lt hb
  have hx := d.mass_eq
  have hi := Integrable.of_integral_ne_zero (hx.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have ht := finite hi d.h0 d.hS
  let a := evolution ν hν hγ.le hg.le ht (fun _ => p_positive ν d.h0 hn hx)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope a.gap a.rate (show (1:ℝ) < 2 by norm_num)
    (fun t ht => (a.derivative t (one_pos.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => a.derivative t (one_pos.trans ht.1))
  refine (h γ hiγ ρ d.h0 hx ht hz s (Ioo_subset_Icc_self hs)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  change a.rate s ≤ _
  have h1 : -a.gap 1 ≤ deficit ν γ P ρ := (d.gap hν hγ hg hn one_pos).2
  have h2 : 0 ≤ -a.gap 2 := (d.gap hν hγ hg hn (by norm_num : (0:ℝ) < 2)).1
  rw [he]
  norm_num
  linarith

private theorem vanishes {z : ℕ → ℂ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ j, ‖z j‖ ^ 2 ≤ b j) :
    Tendsto z atTop (𝓝 0) := by
  have ht := hb.sqrt
  rw [Real.sqrt_zero] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun j => ?_) ht)
  exact (Real.sqrt_sq (norm_nonneg (z j))).symm.trans_le (Real.sqrt_le_sqrt (h j))

variable {ρ : ℕ → Circle → ℝ}
    {P : ℕ → (Fin n → Circle) → ℝ}

/-- Vanishing of the two normalizations along centred sequences. -/
theorem decay_compact (hν : ν.real univ = 2 * π) {a c : ℝ} (ha : 0 < a) (hc : c < 1)
    {γ : ℕ → ℝ} (hγ : ∀ j, γ j ∈ Icc a c) (hn : 0 < n)
    (d : ∀ j, CircleData ν (P j) (ρ j)) (hz : ∀ j, circleModes ν (ρ j) 0 = 0)
    {b T : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (ht : ∀ j, 0 < T j)
    (h1 : ∀ j, deficit ν (γ j) (P j) (ρ j) ≤ b j)
    (h2 : ∀ j, deficit ν (γ j) (P j) (ρ j) ≤ b j * T j) (k : ℕ) :
    Tendsto (fun j => circleModes ν (ρ j) k) atTop (𝓝 0) ∧
    Tendsto (fun j => circleModes ν (ρ j) k / (√(T j) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C, hc, h⟩ := mode_bound_compact hν ha hc hn k
  have hlim := hb.const_mul C
  rw [mul_zero] at hlim
  have h' (j) := h _ (hγ j) _ _ (d j) (hz j)
  refine ⟨vanishes hlim fun j => (h' j).trans (mul_le_mul_of_nonneg_left (h1 j) hc.le),
    vanishes hlim fun j => ?_⟩
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (ht j).le, div_le_iff₀ (ht j), mul_assoc]
  exact (h' j).trans (mul_le_mul_of_nonneg_left (h2 j) hc.le)

end Thermal.Stability.Rate.Leading
