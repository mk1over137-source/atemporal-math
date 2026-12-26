/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Characteristic-function bias of a conditional expectation

Integrating the derivative of the exponential remainder gives a global
quadratic bound. The residual is orthogonal to the bounded phase of the
conditional mean. This removes the first-order term at every real frequency.
-/

namespace DensityEstimate

open MeasureTheory Complex
open scoped ProbabilityTheory

theorem exp_remainder (s : ℝ) :
    ‖Complex.exp (s * I) - 1 - s * I‖ ≤ s^2 / 2 := by
  let r (u : ℝ) : ℂ := ((u*s : ℝ) : ℂ) * I
  let D (u : ℝ) := (Complex.exp (r u) - 1) * (s * I)
  have hd (u : ℝ) : HasDerivAt (fun v => Complex.exp (r v) - r v) (D u) u := by
    have hr : HasDerivAt r (s * I) u := by
      simpa only [r, one_mul] using (((hasDerivAt_id' u).mul_const s).ofReal_comp.mul_const I)
    simpa only [D, sub_mul, one_mul] using hr.cexp.fun_sub hr
  have hr : Continuous r :=
    (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const
  have hD : Continuous D :=
    ((Complex.continuous_exp.comp hr).sub continuous_const).mul continuous_const
  have he : ∫ u in (0:ℝ)..1, D u = Complex.exp (s * I) - 1 - s * I := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (hD.intervalIntegrable _ _)]
    simp [r]
    ring
  rw [← he]
  have h : ‖∫ u in (0:ℝ)..1, D u‖ ≤ ∫ u in (0:ℝ)..1, u * s^2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
    filter_upwards with u hu
    unfold D r
    rw [norm_mul, mul_comm _ I]
    apply le_trans (mul_le_mul_of_nonneg_right
      Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _))
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu.1, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]
  rw [intervalIntegral.integral_mul_const (s^2), integral_id] at h
  linarith only [h]

private noncomputable def wave (t x : ℝ) := Complex.exp (((t*x : ℝ) : ℂ) * I)

private theorem wave_norm (t x : ℝ) : ‖wave t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem wave_error (t x y : ℝ) :
    ‖wave t x - wave t y - (x - y) • (wave t y * (t * I))‖ ≤
      t^2 / 2 * (x - y)^2 := by
  have he : wave t x = wave t y * wave t (x-y) := by
    unfold wave
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    ring
  rw [he, Complex.real_smul]
  have hid : wave t y * wave t (x-y) - wave t y - ↑(x - y) * (wave t y * (t * I)) =
      wave t y * (wave t (x-y) - 1 - ↑(t * (x-y)) * I) := by
    rw [Complex.ofReal_mul]
    ring
  rw [hid, norm_mul, wave_norm, one_mul]
  exact (exp_remainder (t*(x-y))).trans_eq (by ring)

private theorem wave_continuous (t : ℝ) : Continuous (wave t) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}

private theorem wave_integrable (hx : Integrable X μ) (t : ℝ) :
    Integrable (fun ω => wave t (X ω)) μ :=
  Integrable.of_bound ((wave_continuous t).comp_aestronglyMeasurable hx.1) 1
    (Filter.Eventually.of_forall fun _ => (wave_norm _ _).le)

omit [IsFiniteMeasure μ] in
private theorem wave_map (hx : AEMeasurable X μ) (t : ℝ) :
    charFun (μ.map X) t = ∫ ω, wave t (X ω) ∂μ := by
  rw [charFun_apply_real]
  simp_rw [← Complex.ofReal_mul]
  exact integral_map hx (wave_continuous t).aestronglyMeasurable

private theorem orthogonal (hm : m ≤ m₀) (hx : Integrable X μ)
    {G : Ω → ℂ} (hG : StronglyMeasurable[m] G) {B : ℝ} (hb : ∀ ω, ‖G ω‖ ≤ B) :
    Integrable ((X - μ[X | m]) • G) μ ∧
      (∫ ω, ((X - μ[X | m]) • G) ω ∂μ) = 0 := by
  have hy : Integrable μ[X | m] μ := integrable_condExp
  have hi : Integrable ((X - μ[X | m]) • G) μ :=
    (hx.sub hy).smul_bdd B (hG.mono hm).aestronglyMeasurable (Filter.Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  rw [← integral_condExp hm]
  refine (integral_congr_ae
    (condExp_smul_of_aestronglyMeasurable_right (hx.sub hy) hi hG.aestronglyMeasurable)).trans ?_
  have he := condExp_sub hx hy m
  rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp hy, sub_self] at he
  refine (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_).trans (integral_zero _ _)
  filter_upwards [he] with ω hω
  change μ[X - μ[X | m] | m] ω • G ω = 0
  rw [hω, Pi.zero_apply, zero_smul]

/-- In radian frequency t, the bias of replacing a real square-integrable
variable by its conditional expectation is bounded by half the squared
frequency times the mean squared projection error. -/
theorem charFun_projection (hm : m ≤ m₀) (hx : MemLp X 2 μ) (t : ℝ) :
    ‖charFun (μ.map X) t - charFun (μ.map μ[X | m]) t‖ ≤
      t^2 / 2 * ∫ ω, (X ω - μ[X | m] ω)^2 ∂μ := by
  let Y := μ[X | m]
  let G (ω : Ω) := wave t (Y ω) * (t * I)
  have hY : StronglyMeasurable[m] Y := stronglyMeasurable_condExp
  have hG : StronglyMeasurable[m] G :=
    ((wave_continuous t).comp_stronglyMeasurable hY).mul stronglyMeasurable_const
  have hb (ω) : ‖G ω‖ ≤ ‖(t : ℂ) * I‖ := by
    unfold G
    rw [norm_mul, wave_norm, one_mul]
  have hi : Integrable X μ := hx.integrable (by norm_num)
  have hy : Integrable Y μ := integrable_condExp
  obtain ⟨hiG, hz⟩ := orthogonal hm hi hG hb
  have hsq : Integrable (fun ω => (X ω - Y ω)^2) μ :=
    (hx.sub (hx.condExp (m := m) (by norm_num))).integrable_sq
  rw [wave_map hi.aemeasurable, wave_map hy.aemeasurable,
    ← integral_sub (wave_integrable hi t) (wave_integrable hy t)]
  have hs := (wave_integrable hi t).sub' (wave_integrable hy t)
  rw [← sub_zero (∫ ω, wave t (X ω) - wave t (Y ω) ∂μ), ← hz,
    ← integral_sub hs hiG, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hsq.const_mul (t^2/2))
    (Filter.Eventually.of_forall fun ω => wave_error t (X ω) (Y ω))

end DensityEstimate
