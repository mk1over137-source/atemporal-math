/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Formalization assisted by Codex (OpenAI), 23 December 2026.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The supporting plane in the entropy dissipation

The error of the homogeneous tangent is a sum of two weighted KL integrands.
For a positive pair of densities, integration against the inverse squared
distance controls equality up to common normalization. This treats the
two-point integral representation of (5).
-/

open MeasureTheory InformationTheory

namespace Thermal

/-- The difference between the symmetrized logarithmic perspective at
(a,b) and its supporting plane at (u,v). -/
noncomputable def pairGap (a b u v : ℝ) : ℝ :=
  (a - b) * (Real.log a - Real.log b) -
    ((a - b) * (Real.log u - Real.log v) + (u - v) * (a / u - b / v))

section Scalar

variable {a b u v : ℝ}

private theorem scaled_kl (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    a * v / u * klFun (b * u / (a * v)) =
      b * (Real.log b + Real.log u - (Real.log a + Real.log v)) + a * v / u - b := by
  rw [klFun, Real.log_div (by positivity) (by positivity),
    Real.log_mul hb.ne' hu.ne', Real.log_mul ha.ne' hv.ne']
  field_simp

/-- A decomposition avoiding differentiation of the singular kernel. -/
theorem pairGap_eq (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    pairGap a b u v = a * v / u * klFun (b * u / (a * v)) +
      b * u / v * klFun (a * v / (b * u)) := by
  rw [scaled_kl ha hb hu hv, scaled_kl hb ha hv hu, pairGap]
  field_simp
  ring

/-- Pointwise inequality for the entropy dissipation. -/
theorem pairGap_nonneg (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    0 ≤ pairGap a b u v := by
  rw [pairGap_eq ha hb hu hv]
  exact add_nonneg (mul_nonneg (by positivity) (klFun_nonneg (by positivity)))
    (mul_nonneg (by positivity) (klFun_nonneg (by positivity)))

/-- The only degeneracy is simultaneous positive rescaling. -/
theorem pairGap_eq_zero_iff (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    pairGap a b u v = 0 ↔ a * v = b * u := by
  have h₁ : 0 ≤ a * v / u * klFun (b * u / (a * v)) :=
    mul_nonneg (by positivity) (klFun_nonneg (by positivity))
  have h₂ : 0 ≤ b * u / v * klFun (a * v / (b * u)) :=
    mul_nonneg (by positivity) (klFun_nonneg (by positivity))
  rw [pairGap_eq ha hb hu hv, add_eq_zero_iff_of_nonneg h₁ h₂,
    mul_eq_zero, mul_eq_zero, klFun_eq_zero_iff (by positivity),
    klFun_eq_zero_iff (by positivity), div_eq_one_iff_eq (by positivity),
    div_eq_one_iff_eq (by positivity)]
  simp [ne_of_gt (show 0 < a * v / u by positivity),
    ne_of_gt (show 0 < b * u / v by positivity), eq_comm]

end Scalar

section Integral

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {m p : X → ℝ}

/-- Two-point error, including the kernel and the factor 1/2. The value on
the diagonal is zero using division in the real field. -/
noncomputable def tangentKernel (m p : X → ℝ) (z : X × X) : ℝ :=
  pairGap (m z.1) (m z.2) (p z.1) (p z.2) / (2 * dist z.1 z.2 ^ 2)

/-- The integrated tangent bound on any metric space. -/
theorem tangent_nonneg (hm : ∀ x, 0 < m x) (hp : ∀ x, 0 < p x) :
    0 ≤ ∫ z, tangentKernel m p z ∂μ.prod μ := by
  exact integral_nonneg fun z => div_nonneg
    (pairGap_nonneg (hm _) (hm _) (hp _) (hp _)) (by positivity)

/-- For positive densities of unit mass, saturation forces equality almost
everywhere. Integrability prevents the integral from vanishing by default. -/
theorem eq_of_tangent_zero [SFinite μ] (hm : ∀ x, 0 < m x) (hp : ∀ x, 0 < p x)
    (mm : ∫ x, m x ∂μ = 1) (mp : ∫ x, p x ∂μ = 1)
    (hi : Integrable (tangentKernel m p) (μ.prod μ))
    (h : ∫ z, tangentKernel m p z ∂μ.prod μ = 0) : m =ᵐ[μ] p := by
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => div_nonneg
    (pairGap_nonneg (hm _) (hm _) (hp _) (hp _)) (by positivity)) hi).mp h
  have pairs : ∀ᵐ z ∂μ.prod μ, m z.1 * p z.2 = m z.2 * p z.1 := by
    filter_upwards [hz] with z he
    by_cases hdiag : z.1 = z.2
    · rw [hdiag]
    change pairGap _ _ _ _ / (2 * dist z.1 z.2 ^ 2) = 0 at he
    have hd : 0 < dist z.1 z.2 := dist_pos.mpr hdiag
    apply (pairGap_eq_zero_iff (hm _) (hm _) (hp _) (hp _)).mp
    exact (div_eq_zero_iff.mp he).resolve_right (by positivity)
  filter_upwards [Measure.ae_ae_of_ae_prod pairs] with x hx
  have he : (∫ y, m x * p y ∂μ) = ∫ y, m y * p x ∂μ := integral_congr_ae hx
  rwa [integral_const_mul, integral_mul_const, mm, mp, mul_one, one_mul] at he

end Integral

end Thermal
