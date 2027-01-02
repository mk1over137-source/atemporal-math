/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabCompactScalar
public import Thermal.SharpMarginal

@[expose] public section

/-!
# The exact centred energy on the circle

We subtract the uniform density in each argument before truncating the
logarithm. The signed quadratic form then admits normalization by entropy.
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal.Stability.Cutoff

open Poisson

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ}

/-- Integral of the inverse square root chord, independent of the centre. -/
def chordMass (ν : Measure Circle) := ∫ y, dist (1 : Circle) y ^ (-(1 / 2 : ℝ)) ∂ν

omit [ν.IsHaarMeasure] in
theorem chordMass_nonneg : 0 ≤ chordMass ν :=
  integral_nonneg fun _ => rpow_nonneg dist_nonneg _

private theorem chord_log_bound (x y : Circle) :
    ‖-log (dist x y)‖ ≤ 2 + 2 * dist x y ^ (-(1 / 2 : ℝ)) := by
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with h | h
  · rw [← h, Real.log_zero, neg_zero, norm_zero]
    positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hd : dist x y ≤ 2 := by
      change dist (x : ℂ) (y : ℂ) ≤ _
      rw [dist_eq_norm]
      simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (x : ℂ) (y : ℂ)
    linarith only [hd, log_le_self h.le, rpow_nonneg h.le (-(1 / 2))]
  · rw [rpow_def_of_pos h]
    linarith only [add_one_le_exp (log (dist x y) * (-(1 / 2)))]

private theorem log_majorant (ν : Measure Circle) [ν.IsHaarMeasure] (x : Circle) :
    Integrable (fun y => -log (dist x y)) ν ∧
      (∫ y, ‖-log (dist x y)‖ ∂ν) ≤ 2 * ν.real univ + 2 * chordMass ν := by
  have hb : Integrable (fun y => 2 + 2 * dist x y ^ (-(1 / 2 : ℝ))) ν :=
    (integrable_const (μ := ν) (2 : ℝ)).add
      ((singular_integrable ν x).const_mul 2)
  have hi : Integrable (fun y => -log (dist x y)) ν :=
    hb.mono' (by exact Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ (chord_log_bound x))
  refine ⟨hi, (integral_mono hi.norm hb (chord_log_bound x)).trans ?_⟩
  rw [integral_add (integrable_const _) ((singular_integrable ν x).const_mul 2),
    integral_const_mul, integral_singular, integral_const, smul_eq_mul, mul_comm _ (2 : ℝ)]
  exact le_rfl

private theorem potential_kernel (hρ : Measurable ρ) (hi : Integrable ρ ν) :
    Integrable (fun z : Circle × Circle => ρ z.1 * -log (dist z.1 z.2)) (ν.prod ν) := by
  apply (integrable_prod_iff (by exact Measurable.aestronglyMeasurable (by fun_prop))).mpr
  refine ⟨ae_of_all _ fun x => (log_majorant ν x).1.const_mul (ρ x), ?_⟩
  have hf : Measurable fun z : Circle × Circle => ‖ρ z.1 * -log (dist z.1 z.2)‖ := by
    fun_prop
  apply (hi.norm.mul_const (2 * ν.real univ + 2 * chordMass ν)).mono'
    hf.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  simp_rw [norm_mul, integral_const_mul]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (log_majorant ν x).2 (norm_nonneg _)

private theorem mean_zero (ν : Measure Circle) [ν.IsHaarMeasure] (x : Circle) :
    ∫ y, -log (dist x y) ∂ν = 0 := by
  have h := Sharp.potential ν 1 x
  rw [circlePotential] at h
  simp only [Sharp.ρ, Nat.cast_one, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- The logarithmic potential is integrable with zero mean. The defining
integral converges absolutely at almost every centre. -/
theorem potential_mean (hρ : Measurable ρ) (hi : Integrable ρ ν) :
    Integrable (circlePotential ν ρ) ν ∧ (∫ x, circlePotential ν ρ x ∂ν) = 0 ∧
      ∀ᵐ x ∂ν, Integrable (fun y => ρ y * -log (dist x y)) ν := by
  have hk := potential_kernel hρ hi
  have hk' : Integrable (fun z : Circle × Circle => ρ z.2 * -log (dist z.1 z.2))
      (ν.prod ν) := by
    apply hk.swap.congr
    exact ae_of_all _ fun z => by simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
      dist_comm z.2 z.1]
  refine ⟨hk'.integral_prod_left, ?_, hk'.prod_right_ae⟩
  unfold circlePotential
  rw [← integral_prod _ hk', integral_prod_symm _ hk']
  simp_rw [dist_comm _ (_ : Circle), integral_const_mul, mean_zero, mul_zero, integral_zero]

/-- Write the interaction in terms of the signed difference from the uniform
density before taking a cutoff. -/
theorem centred_energy (hρ : Measurable ρ) (hi : Integrable ρ ν) (h0 : ∀ z, 0 ≤ ρ z)
    (hS : Integrable (fun z => ρ z * log (ρ z)) ν) (c : ℝ) :
    (∫ x, ρ x * circlePotential ν ρ x ∂ν) =
      ∫ x, ∫ y, (ρ x - c) * (ρ y - c) * -log (dist x y) ∂ν ∂ν := by
  obtain ⟨hv, hv0, hi'⟩ := potential_mean hρ hi
  obtain ⟨A, -, hb⟩ := V_bounded hi h0 hS
  have hU : Integrable (fun x => ρ x * circlePotential ν ρ x) ν :=
    hi.mul_bdd hv.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))
  symm
  calc
    _ = ∫ x, ρ x * circlePotential ν ρ x - c * circlePotential ν ρ x ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hi'] with x hx
      simp_rw [mul_assoc (ρ x - c), integral_const_mul, sub_mul (ρ x)]
      simp_rw [sub_mul (ρ _), integral_sub hx ((log_majorant ν x).1.const_mul c),
        integral_const_mul, mean_zero, mul_zero, sub_zero, circlePotential]
    _ = _ := by rw [integral_sub hU (hv.const_mul _), integral_const_mul, hv0, mul_zero, sub_zero]

end Thermal.Stability.Cutoff
