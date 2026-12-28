/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.Evolution
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The vanishing case of dissipation

The first shift gives one continuous scalar function whose sum over independent
coordinates is constant. The diagonal is null, so continuity and full support
are used before evaluating there. The scalar outer-function argument below
then gives the normalized Poisson shape without a division at a boundary zero.
-/

open MeasureTheory Filter Topology Real
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Thermal

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace X] [MeasurableSpace X]
  {n : ℕ} {γ : ℝ} {ω : Measure X} {t : ℕ → ℂ}

/-- Equality of the weighted estimate pins every first shift at every positive time. -/
theorem Evolution.saturated [SFinite ω] (a : Evolution n γ X t) (model : a.Model E F ω)
    (hγ : 0 < γ) (hγ' : γ < 1) (hn : 0 < n)
    (hz : Tendsto (fun s => log (partition a.ref γ a.V a.p s)) (𝓝[>] 0)
      (𝓝 (γ * ∑' k : ℕ, ((k : ℝ) + 1) * ‖t k‖ ^ 2))) (s : ℝ) (hs : 0 < s) :
    let u := (model s hs).1
    (∫ x, u.m x ∂ω = 1) → (∫ x, u.p x ∂ω = 1) →
    Integrable (tangentKernel u.m u.p) (ω.prod ω) →
    (∀ k, radialMode t s k = conj (u.a.q k)) ∧ u.m =ᵐ[ω] u.p ∧
      (∑ i, u.a.B i u.a.G) = u.a.K (u.a.q 0) ∧ ∀ i, u.a.B i u.a.G = u.a.J i (u.a.T u.a.b) := by
  have h := a.right_limit hz
  rw [sub_self] at h
  have he := flow_boundary_eq a.derivative (a.rate_nonneg model hγ hγ'.le) h a.limit s hs
  exact (model s hs).1.saturated (model s hs).2.derivative hγ hγ' hn
    (summable_radialMode a.finite hs) he

/-- The almost-everywhere sum constraint determines the one-point function. -/
theorem constant_of_sum {μ : Measure (Fin n → X)} [μ.IsOpenPosMeasure] {h : X → ℂ}
    {c : ℂ} (hn : 0 < n) (hc : Continuous h)
    (hs : ∀ᵐ x ∂μ, ∑ i, h (x i) = c) (z : X) : h z = c / n := by
  have he : (fun x : Fin n → X => ∑ i, h (x i)) = fun _ => c :=
    Measure.eq_of_ae_eq hs (by fun_prop) continuous_const
  have hz := congrFun he (fun _ => z)
  apply (eq_div_iff (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)).mpr
  simpa [mul_comm] using hz

omit [MetricSpace X] in
/-- Once the first shift has constant ratio, its norm and the constant Fourier
coefficient determine the Poisson numerator. -/
theorem poisson_of_first_shift {b h z : X → ℂ} {b₀ c : ℂ} {m : X → ℝ}
    (hm : ∫ x, m x ∂ω = 1) (hb : b₀ ≠ 0) (hc : ∀ x, h x = c)
    (hs : (∫ x, m x * ‖h x‖ ^ 2 ∂ω) + ‖b₀‖ ^ 2 = 1)
    (houter : ∀ x, ‖b x‖ ^ 2 = m x)
    (hshift : ∀ x, (1 - h x * z x) * b x = b₀) :
    ‖c‖ < 1 ∧ ∀ x, m x = (1 - ‖c‖ ^ 2) / ‖1 - c * z x‖ ^ 2 := by
  simp_rw [hc] at hs hshift
  rw [integral_mul_const, hm, one_mul] at hs
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hb)
  refine ⟨by nlinarith, fun x => ?_⟩
  have hn := mt (fun h => (hshift x).symm.trans (mul_eq_zero_of_left h _)) hb
  rw [← houter, eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)), mul_comm,
    ← mul_pow, ← norm_mul, hshift]
  linarith

end Thermal
