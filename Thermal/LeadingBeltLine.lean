/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltBeta

@[expose] public section

/-!
# Transform the surplus on a half-line to the beta integral
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {p t g : ℝ}

/-- The surplus of two nonnegative profiles. -/
def surplusAt (g a c : ℝ) : ℝ := (a ^ g + c ^ g) ^ g⁻¹ - a - c

/-- The homogeneous surplus at the ratio of the two limiting densities. -/
def line (g x : ℝ) : ℝ := surplusAt g (x ^ 2)⁻¹ 1

private def chart (p t : ℝ) : ℝ := (t / (1 - t)) ^ p

private theorem chart_pos (p : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < chart p t :=
  Real.rpow_pos_of_pos (div_pos ht.1 (sub_pos.mpr ht.2)) _

private theorem chart_mono (hp : 0 < p) : MonotoneOn (chart p) (Ioo 0 1) := by
  intro x hx y hy h
  exact Real.rpow_le_rpow (div_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
    (div_le_div₀ hy.1.le h (sub_pos.mpr hy.2) (sub_le_sub_left h _)) hp.le

private theorem chart_image (hp : 0 < p) : chart p '' Ioo 0 1 = Ioi (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact chart_pos p ht
  intro hx
  have h := Real.rpow_pos_of_pos (show 0 < x from hx) p⁻¹
  let y := x ^ p⁻¹
  have hy : 0 < 1 + y := add_pos one_pos h
  refine ⟨y / (1 + y), ⟨div_pos h hy, (div_lt_one hy).mpr (lt_add_of_pos_left _ one_pos)⟩, ?_⟩
  rw [chart, show y / (1 + y) / (1 - y / (1 + y)) = y by field_simp; ring]
  exact Real.rpow_inv_rpow (show 0 ≤ x from le_of_lt hx) hp.ne'

private theorem chart_deriv (p : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (chart p) (p * chart p t / (t * (1 - t))) t := by
  have hx := ht.1
  have hv := sub_pos.mpr ht.2
  have hy := div_pos hx hv
  have hd := hasDerivAt_id' t
  have he := (hd.div (hd.const_sub 1) hv.ne').rpow_const (p := p) (Or.inl hy.ne')
  unfold chart
  convert he using 1
  simp only [Pi.div_apply, Real.rpow_sub_one hy.ne']
  field_simp
  ring

private theorem chart_power (hh : g ≠ 0) (hp : 2 * p = g⁻¹) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((chart p t ^ 2)⁻¹ ^ g + (1:ℝ) ^ g) ^ g⁻¹ = ((t ^ p) ^ 2)⁻¹ := by
  have hx := ht.1
  have hv := sub_pos.mpr ht.2
  have hy := div_pos hx hv
  rw [Real.inv_rpow (sq_nonneg _), chart, ← Real.rpow_two, ← Real.rpow_mul hy.le,
    mul_comm p 2, hp, Real.rpow_inv_rpow hy.le hh, Real.one_rpow]
  rw [show (t / (1 - t))⁻¹ + 1 = t⁻¹ by field_simp; ring,
    Real.inv_rpow hx.le, ← hp, mul_comm 2 p, Real.rpow_mul hx.le, Real.rpow_two]

private theorem chart_value (hh : g ≠ 0) (hp : 2 * p = g⁻¹) (ht : t ∈ Ioo (0 : ℝ) 1) :
    p * chart p t / (t * (1 - t)) * line g (chart p t) = p * integrand p t := by
  have hx := ht.1
  have hv := sub_pos.mpr ht.2
  have hb := mul_pos hx hv
  have hu := Real.rpow_pos_of_pos hx p
  have hw := Real.rpow_pos_of_pos hv p
  rw [line, surplusAt, chart_power hh hp ht, chart, Real.div_rpow hx.le hv.le, integrand,
    mul_comm 2 p, Real.rpow_mul hx.le, Real.rpow_two, Real.rpow_mul hv.le,
    Real.rpow_two, Real.rpow_neg hb.le, Real.mul_rpow hx.le hv.le]
  field_simp
  ring

private theorem half_line_mass (hh : g ≠ 0) (hp : 2 * p = g⁻¹) (hl : 1 / 2 < p) (hu : p < 1) :
    (∫ x in Ioi (0 : ℝ), line g x) =
      (4 * p - 2) * (Gamma (1 - p) ^ 2 / Gamma (2 * (1 - p))) := by
  have h := one_half_pos.trans hl
  rw [← chart_image h,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun t ht => (chart_deriv p ht).hasDerivWithinAt) (chart_mono h),
    ← integrand_mass hl hu]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => chart_value hh hp ht

/-- Both angular branches contribute the same value. -/
theorem line_mass (hl : 1 / 2 < g) (hu : g < 1) :
    (∫ x, line g x) = 2 * ((4 * (1 / (2 * g)) - 2) *
      (Gamma (1 - 1 / (2 * g)) ^ 2 / Gamma (2 * (1 - 1 / (2 * g))))) := by
  have hg := one_half_pos.trans hl
  have h : 0 < 2 * g := by positivity
  have he : 2 * (1 / (2 * g)) = g⁻¹ := by field_simp
  have eq : (fun x => line g |x|) = line g := by
    funext x
    rw [line, line, sq_abs]
  rw [← eq, integral_comp_abs, half_line_mass hg.ne' he ((lt_div_iff₀ h).mpr (by linarith))
    ((div_lt_one h).mpr (by linarith))]

end Thermal.Stability.Rate.Leading.Belt
