/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTemperature

@[expose] public section

/-!
# Weak product limits with moving ensemble weights
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {n : ℕ} {ν : Measure Circle} [IsFiniteMeasure ν]
    {u : ℕ → Fin n → Circle → ℝ} {B : ℝ}

private theorem weighted_integrable {w : (Fin n → Circle) → ℝ} (hw : Continuous w)
    {v : Fin n → Circle → ℝ} (hi : ∀ i, Integrable (v i) ν) :
    Integrable (fun x => w x * ∏ i, v i (x i)) (Measure.pi fun _ => ν) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  exact (Integrable.fintype_prod (f := v) (μ := fun _ => ν) hi).bdd_mul
    hw.aestronglyMeasurable (ae_of_all _ fun x => hM x (mem_univ _))

private theorem tensor_bound (w : C(Fin n → Circle, ℝ)) (hu : ∀ j i, Integrable (u j i) ν)
    (hb : ∀ j i, ∫ z, |u j i z| ∂ν ≤ B) (j : ℕ) :
    ‖∫ x, w x * ∏ i, u j i (x i) ∂Measure.pi (fun _ => ν)‖ ≤ ‖w‖ * B ^ n := by
  have hi := Integrable.fintype_prod (f := fun i z => |u j i z|) (μ := fun _ => ν)
    fun i => (hu j i).abs
  refine (norm_integral_le_of_norm_le (hi.const_mul ‖w‖) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [norm_mul, norm_prod]
    simp only [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm _)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  · rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i z => |u j i z|)]
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => integral_nonneg (fun z => abs_nonneg (u j i z)) (μ := ν))
      (fun i _ => hb j i)
    simpa using mul_le_mul_of_nonneg_left h (norm_nonneg w)

/-- The weak tensor test remains valid for the reference density with moving parameter. -/
theorem tensor_limit_moving (hu : ∀ j i, Integrable (u j i) ν)
    (hb : ∀ j i, ∫ z, |u j i z| ∂ν ≤ B) (a : Fin n)
    (hz : ∀ j, ∫ z, u j a z ∂ν = 0)
    (hm : ∀ k, Tendsto (fun j => circleModes ν (u j a) k) atTop (𝓝 0))
    {γ : ℕ → ℝ} {g : ℝ} (hp : ∀ j, 0 < γ j) (hg : 0 < g)
    (ht : Tendsto γ atTop (𝓝 g)) :
    Tendsto (fun j => ∫ x, Sharp.P n (γ j) x * ∏ i, u j i (x i) ∂Measure.pi (fun _ => ν))
      atTop (𝓝 0) := by
  let v j := ensembleMap n ⟨γ j, hp j⟩ - ensembleMap n ⟨g, hg⟩
  have h₁ := tensor_limit ν hu hb a hz hm (Sharp.P_continuous n hg.le)
  have h₂ := (ensembleMap_limit n hp hg ht).mul_const (B ^ n)
  rw [zero_mul] at h₂
  have h₃ : Tendsto (fun j => ∫ x, v j x * ∏ i, u j i (x i) ∂Measure.pi (fun _ => ν))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun j => tensor_bound (v j) hu hb j) h₂)
  have h := h₃.add h₁
  rw [zero_add] at h
  refine h.congr fun j => ?_
  simp only [v, ensembleMap, sub_apply, ContinuousMap.coe_mk, sub_mul,
    integral_sub (weighted_integrable (Sharp.P_continuous n (hp j).le) (hu j))
      (weighted_integrable (Sharp.P_continuous n hg.le) (hu j)), sub_add_cancel]

end Thermal.Stability.Rate.Leading
