/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Formalization assisted by Codex (OpenAI), 23 December 2026.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.FlowPartition
public import Thermal.GibbsWeight
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Computing the rate from the summed marginal

The unit-modulus map is the point z on the circle. The Fourier modes of the
time derivative of the potential are integrated against the intensity. The
logarithmic derivative of the other factor is integrated separately.
-/

open MeasureTheory

namespace Thermal

variable {X : Type*} [MeasurableSpace X] {n : ℕ} {μ : Measure (Fin n → X)}
  {ν : Measure X} {w q : ℕ → ℂ} {γ s C : ℝ} {V V' p p' : ℝ → X → ℝ}

/-- Integrate the real part of the differentiated analytic series. The
positive Fourier moments have no conjugation in this convention. -/
theorem integral_of_mode_expansion {ρ U : X → ℝ} {z : X → ℂ}
    (hr : Integrable ρ ν) (hz : Measurable z) (hu : ∀ x, ‖z x‖ = 1)
    (hw : Summable fun k => ‖w k‖)
    (hU : ∀ x, U x = -(∑' k : ℕ, (w k * z x ^ (k + 1)).re))
    (hq : ∀ k : ℕ, q k = ∫ x, (ρ x : ℂ) * z x ^ (k + 1) ∂ν) :
    (∫ x, ρ x * U x ∂ν) = -(∑' k, (w k * q k).re) := by
  let f (k : ℕ) (x : X) := w k * ((ρ x : ℂ) * z x ^ (k + 1))
  have hf (k : ℕ) : Integrable (f k) ν := by
    refine Integrable.const_mul (Integrable.mul_bdd (hr.ofReal (𝕜 := ℂ))
      (hz.pow_const (k + 1)).aestronglyMeasurable (c := 1) ?_) _
    exact ae_of_all _ fun x => by simp [norm_pow, hu]
  have hsum : Summable fun k => ∫ x, ‖(f k x).re‖ ∂ν := by
    apply Summable.of_norm_bounded (hw.mul_right (∫ x, ‖ρ x‖ ∂ν))
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine (integral_mono (hf k).re.norm (hf k).norm (fun x => ?_)).trans ?_
    · exact (Real.norm_eq_abs _).le.trans (Complex.abs_re_le_norm _)
    · simp [f, norm_pow, hu, integral_const_mul]
  have hreal (k : ℕ) : Integrable (fun x => (f k x).re) ν := (hf k).re
  have hmoment (k : ℕ) : (w k * q k).re = ∫ x, (f k x).re ∂ν := by
    have he : (∫ x, (f k x).re ∂ν) = (∫ x, f k x ∂ν).re := integral_re (hf k)
    rw [he, hq]
    simp only [f, integral_const_mul]
  simp_rw [hmoment]
  rw [integral_tsum_of_summable_integral_norm hreal hsum, ← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [hU, mul_neg, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k => ?_
  dsimp [f]
  rw [mul_left_comm (w k)]
  simp [Complex.mul_re]

/-- Data needed to evaluate the derivative from one-body quantities.
The density ρ is the summed marginal, hence its mass is n. -/
structure RateInputs (μ : Measure (Fin n → X)) (ν : Measure X) (γ : ℝ)
    (V V' p p' : ℝ → X → ℝ) (s : ℝ) (w q : ℕ → ℂ) (C : ℝ) where
  /-- Summed marginal of the tilted joint law. -/
  ρ : X → ℝ
  /-- Circle coordinate for the Fourier series. -/
  z : X → ℂ
  marginal : HasSummedMarginal μ ν
    (fun x => tilt γ V p s x / partition μ γ V p s) ρ
  density : Measurable (fun x : Fin n → X => tilt γ V p s x / partition μ γ V p s)
  measurable : Measurable ρ
  nonneg : ∀ x, 0 ≤ ρ x
  finite : Integrable ρ ν
  coordinate : Measurable z
  unit : ∀ x, ‖z x‖ = 1
  modes : Summable fun k => ‖w k‖
  expansion : ∀ x, V' s x = -(∑' k : ℕ, (w k * z x ^ (k + 1)).re)
  moment : ∀ k : ℕ, q k = ∫ x, (ρ x : ℂ) * z x ^ (k + 1) ∂ν
  ratio : (∫ x, ρ x * (p' s x / p s x) ∂ν) = -(n * C)
  potential : Measurable (V' s)
  ratio_meas : Measurable (fun x => p' s x / p s x)
  potential_int : Integrable (fun x => ρ x * V' s x) ν
  ratio_int : Integrable (fun x => ρ x * (p' s x / p s x)) ν

/-- The logarithmic partition rate from the marginal and Fourier moments. -/
theorem RateInputs.derivative (h : RateInputs μ ν γ V V' p p' s w q C) :
    logPartitionRate μ γ V V' p p' s / 2 =
      -γ * (∑' k, (w k * q k).re) - (1 - γ) * n / 2 * C := by
  let f (x : X) := 2 * γ * V' s x + (1 - γ) * (p' s x / p s x)
  have hf : Measurable f := (measurable_const.mul h.potential).add
    (measurable_const.mul h.ratio_meas)
  have hex (x : X) : h.ρ x * f x =
      2 * γ * (h.ρ x * V' s x) + (1 - γ) * (h.ρ x * (p' s x / p s x)) := by
    unfold f
    ring
  have hi : Integrable (fun x => h.ρ x * f x) ν := by
    simp_rw [hex]
    exact (h.potential_int.const_mul _).add (h.ratio_int.const_mul _)
  have hn (x : Fin n → X) : 0 ≤ tilt γ V p s x / partition μ γ V p s :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  have he : logPartitionRate μ γ V V' p p' s = ∫ x, h.ρ x * f x ∂ν :=
    (h.marginal.integrate h.density hn h.measurable h.nonneg hf hi).2
  rw [he]
  simp_rw [hex]
  rw [integral_add (h.potential_int.const_mul _) (h.ratio_int.const_mul _),
    integral_const_mul, integral_const_mul, h.ratio,
    integral_of_mode_expansion h.finite h.coordinate h.unit h.modes h.expansion h.moment]
  ring

end Thermal
