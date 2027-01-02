/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Sharp
public import Thermal.StabDefs

@[expose] public section

/-!
# Product-marginal Gibbs comparison

A probability law with summed marginal ρ is tested against the circular
ensemble weighted by the product of the marginal ratios. The integrability
requirements here are those of the finite-entropy branch of the main result.
-/

open MeasureTheory Real Filter Set

noncomputable section

namespace Thermal.Stability

variable {n : ℕ} {γ : ℝ} {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

/-- Joint reference weight tilted by the one-body density in uniform coordinates. -/
def comparison (n : ℕ) (γ : ℝ) (ρ : Circle → ℝ) (x : Fin n → Circle) : ℝ :=
  Sharp.P n γ x * ∏ i, (ρ (x i) / (n / (2 * π)))

private theorem comparison_formula (γ : ℝ) (hn : 0 < n) {x : Fin n → Circle}
    (hx : Function.Injective x) (hs : ∀ i, 0 < ρ (x i)) :
    0 < comparison n γ ρ x ∧
      log (comparison n γ ρ x) = Sharp.D n γ - 2 * γ * pairSum x +
        (∑ i, log (ρ (x i))) - n * log (n / (2 * π)) := by
  have hc : 0 < (n : ℝ) / (2 * π) := by positivity
  have hp : 0 < Sharp.P n γ x := by
    unfold Sharp.P
    have := chordProduct_pos hx
    positivity
  have hr (i) := div_pos (hs i) hc
  have hprod := Finset.prod_pos (s := Finset.univ) fun i _ ↦ hr i
  unfold comparison
  refine ⟨mul_pos hp hprod, ?_⟩
  rw [log_mul hp.ne' hprod.ne', Sharp.log_P γ hx, log_prod (fun i _ ↦ (hr i).ne')]
  simp_rw [log_div (hs _).ne' hc.ne']
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← add_sub_assoc]

private theorem comparison_integrable {ν : Measure Circle} [IsFiniteMeasure ν]
    (hγ : 0 ≤ γ) (hi : Integrable ρ ν) :
    Integrable (comparison n γ ρ) (Measure.pi fun _ => ν) := by
  have hprod := Integrable.fintype_prod
    (f := fun _ : Fin n => fun z => ρ z / (n / (2 * π))) (μ := fun _ => ν)
    fun _ => hi.div_const _
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Sharp.P_continuous n hγ).continuousOn
  exact hprod.bdd_mul (Sharp.P_continuous n hγ).aestronglyMeasurable
    (ae_of_all _ fun x => hB x (mem_univ _))

private theorem comparison_pairing {ν : Measure Circle} [ν.IsHaarMeasure]
    (γ : ℝ) (hn : 0 < n) (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let f x := P x * log (comparison n γ ρ x)
    (∀ᵐ x ∂μ, 0 < P x → 0 < comparison n γ ρ x) ∧ Integrable f μ ∧
    (∫ x, f x ∂μ) = Sharp.D n γ - 2 * γ * (∫ x, P x * pairSum x ∂μ) +
      (∫ y, ρ y * log (ρ y) ∂ν) - n * log (n / (2 * π)) := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let _ := Weighted.haar_nullSingleton ν
  have hP' := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  obtain ⟨hi, he⟩ := hm.integrate hP hp hρ h0 hρ.log hS
  have hs := hm.positive hP hp hρ h0
  have ha := hP'.mul_const (Sharp.D n γ)
  have hb := hH.const_mul (2 * γ)
  have hc := hP'.mul_const ((n : ℝ) * log (n / (2 * π)))
  dsimp only
  have heq : (fun x => P x * log (comparison n γ ρ x)) =ᵐ[μ]
      fun x => P x * Sharp.D n γ - 2 * γ * (P x * pairSum x) +
        P x * ∑ i, log (ρ (x i)) - P x * (n * log (n / (2 * π))) := by
    filter_upwards [hs, distinct_ae ν] with x hx hx'
    rcases (hp x).eq_or_lt with h | h
    · simp [← h]
    rw [(comparison_formula γ hn hx' (hx h)).2]
    ring
  refine ⟨?_, (((ha.sub' hb).add hi).sub' hc).congr heq.symm, ?_⟩
  · filter_upwards [hs, distinct_ae ν] with x hx hx' h
    exact (comparison_formula γ hn hx' (hx h)).1
  rw [integral_congr_ae heq]
  erw [integral_sub ((ha.sub' hb).add hi) hc,
    integral_add (ha.sub' hb) hi, integral_sub ha hb, integral_const_mul,
    integral_mul_const, integral_mul_const, h1, he, one_mul, one_mul]

/-- Joint entropy dominates marginal entropy up to the log mass of
the product-marginal tilt. No lower bound on ρ is required. -/
theorem marginal_le_joint_add_log (ν : Measure Circle) [ν.IsHaarMeasure] (hγ : 0 ≤ γ)
    (hn : 0 < n) (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    0 < (∫ x, comparison n γ ρ x ∂μ) ∧
      marginal ν n ρ ≤ joint ν γ P + log (∫ x, comparison n γ ρ x ∂μ) := by
  have hρi := Poisson.intensity hρ h0 hp hm h1
  have hi := Integrable.of_integral_ne_zero (hρi.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have hW := comparison_integrable (n := n) hγ hi
  have hw : ∀ x, 0 ≤ comparison n γ ρ x :=
    fun x => mul_nonneg (Sharp.P_nonneg n γ x) (Finset.prod_nonneg
      fun i _ => div_nonneg (h0 (x i)) (by positivity))
  obtain ⟨hs, hL, he⟩ := comparison_pairing γ hn hρ h0 hP hp hm h1 hH hS
  have hP' := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have h := (gibbs hP' hW (ae_of_all _ hp) (ae_of_all _ hw) h1 hs hE hL).1
  refine ⟨mass_pos_of_support hW (ae_of_all _ hp) (ae_of_all _ hw) h1 hs, ?_⟩
  dsimp only [joint, marginal]
  rw [he, Sharp.D] at h
  linarith only [h]

end Thermal.Stability
