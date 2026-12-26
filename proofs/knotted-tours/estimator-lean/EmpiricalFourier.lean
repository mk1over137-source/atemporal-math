/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import LatticeLimit
import Mathlib.Topology.Semicontinuity.Basic

/-! # Uniform error of a sample of truncated Fourier integrals -/

open MeasureTheory Filter Set
open scoped Real
namespace DensityEstimate
noncomputable section

/-- The phase with the frequency convention of the characteristic function. -/
def wave (s x : ℝ) : ℂ := Complex.exp (↑(2 * π * s) * (x : ℂ) * Complex.I)

theorem wave_norm (s x : ℝ) : ‖wave s x‖ = 1 := by
  simpa [wave] using Complex.norm_exp_ofReal_mul_I (2 * π * s * x)

theorem wave_sub (s x y : ℝ) : wave s (x-y) = wave s x * wave s (-y) := by
  simp only [wave, ← Complex.exp_add]
  push_cast
  ring_nf

variable {N : ℕ}

/-- Empirical characteristic function at angular frequency 2πs. -/
def emp (w : Fin N → ℝ) (s : ℝ) := (N:ℂ)⁻¹ * ∑ i, wave s (w i)

theorem emp_le (w : Fin N → ℝ) (s : ℝ) : ‖emp w s‖ ≤ 1 := by
  rw [emp,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans ?_
  simp only [wave_norm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact inv_mul_le_one_of_le₀ le_rfl (Nat.cast_nonneg N)

/-- Average the N cut-off integrals at x. -/
def estimate (B : ℝ) (w : Fin N → ℝ) (x : ℝ) : ℂ :=
  (N:ℂ)⁻¹ * ∑ i, ∫ s in Icc (-B) B, wave s (w i - x)

theorem estimate_eq (B : ℝ) (w : Fin N → ℝ) (x : ℝ) :
    estimate B w x = ∫ s in Icc (-B) B, emp w s * wave s (-x) := by
  simp only [estimate,emp, mul_assoc, Finset.sum_mul, ← wave_sub, integral_const_mul]
  rw [integral_finsetSum]
  intro i _
  exact ContinuousOn.integrableOn_compact isCompact_Icc
    (show Continuous (fun s => wave s (w i - x)) by unfold wave; fun_prop).continuousOn

theorem continuous_estimate (B x : ℝ) :
    Continuous (fun w : Fin N → ℝ => estimate B w x) := by
  simp only [estimate_eq]
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry emp wave
  fun_prop

/-- Restriction to a finite frequency band. -/
def cut (B : ℝ) (φ : ℝ → ℂ) (x : ℝ) :=
  ∫ s in Icc (-B) B, φ s * wave s (-x)

theorem cut_bound {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (B x : ℝ) :
    ‖cut B φ x - cut B ψ x‖ ≤ ∫ s in Icc (-B) B, ‖φ s - ψ s‖ := by
  have h (g : ℝ → ℂ) (hg : Continuous g) :
      IntegrableOn (fun s => g s * wave s (-x)) (Icc (-B) B) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc
      (show Continuous (fun s => g s * wave s (-x)) by unfold wave; fun_prop).continuousOn
  rw [cut,cut,← integral_sub (h φ hφ) (h ψ hψ)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [← sub_mul,norm_mul,wave_norm,mul_one]

/-- Integrated discrepancy of the empirical and population characteristic functions. -/
def discrepancy (μ : Measure ℝ) (w : Fin N → ℝ) (s : ℝ) :=
  ‖emp w s - charFun μ (2*π*s)‖

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem discrepancy_integrable (B : ℝ) :
    Integrable (Function.uncurry (discrepancy (N := N) μ))
      ((Measure.pi (fun _ : Fin N => μ)).prod (volume.restrict (Icc (-B) B))) := by
  refine (integrable_const (2:ℝ)).mono' ?_ (Eventually.of_forall ?_)
  · have hc : Continuous (Function.uncurry (discrepancy (N := N) μ)) := by
      unfold Function.uncurry discrepancy emp wave
      have hc : Continuous (charFun μ) := continuous_charFun
      fun_prop
    exact hc.aestronglyMeasurable
  · rintro ⟨w,s⟩
    simp only [Function.uncurry,discrepancy,norm_norm]
    exact (norm_sub_le _ _).trans (by linarith [emp_le w s, norm_charFun_le_one (μ := μ) (2*π*s)])

/-- Supremum over all real evaluation points of the complex absolute error. -/
def supError (B : ℝ) (f : ℝ → ℂ) (w : Fin N → ℝ) := ⨆ x : ℝ, ‖estimate B w x - f x‖

private theorem pointwise {B R : ℝ} {f : ℝ → ℂ}
    (h : ∀ x, ‖cut B (fun s => charFun μ (2*π*s)) x - f x‖ ≤ R) (w : Fin N → ℝ) (x : ℝ) :
    ‖estimate B w x - f x‖ ≤ (∫ s in Icc (-B) B, discrepancy μ w s) + R := by
  rw [estimate_eq]
  have hc : Continuous (charFun μ) := continuous_charFun
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cut B (fun s => charFun μ (2*π*s)) x) _).trans
    (add_le_add ?_ (h x))
  exact cut_bound (show Continuous (emp w) by unfold emp wave; fun_prop)
    (show Continuous (fun s => charFun μ (2*π*s)) by fun_prop) B x

theorem uniform_error {B R : ℝ} {f : ℝ → ℂ}
    (h : ∀ x, ‖cut B (fun s => charFun μ (2*π*s)) x - f x‖ ≤ R) (w : Fin N → ℝ) :
    (∀ x, ‖estimate B w x - f x‖ ≤ supError B f w) ∧
    supError B f w ≤ (∫ s in Icc (-B) B, discrepancy μ w s) + R := by
  have hb := pointwise μ h w
  exact ⟨fun x => le_ciSup ⟨_,forall_mem_range.mpr hb⟩ x, ciSup_le hb⟩

theorem integrable_supError {B R : ℝ} {f : ℝ → ℂ}
    (h : ∀ x, ‖cut B (fun s => charFun μ (2*π*s)) x - f x‖ ≤ R) :
    Integrable (supError B f) (Measure.pi (fun _ : Fin N => μ)) := by
  have hc : LowerSemicontinuous (supError (N := N) B f) := by
    exact lowerSemicontinuous_ciSup
      (fun w => ⟨_,forall_mem_range.mpr (pointwise μ h w)⟩)
      (fun x => ((continuous_estimate B x).sub continuous_const).norm.lowerSemicontinuous)
  refine ((discrepancy_integrable (N := N) μ B).integral_prod_left.add
    (integrable_const R)).mono' hc.measurable.aestronglyMeasurable ?_
  filter_upwards with w
  obtain ⟨hl,hu⟩ := uniform_error μ h w
  rw [Real.norm_of_nonneg ((norm_nonneg _).trans (hl 0))]
  exact hu
end
end DensityEstimate
