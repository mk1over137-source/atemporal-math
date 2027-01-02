/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateStatement

@[expose] public section

/-!
# Converting between joint entropy, marginal entropy and energy

Only a uniform additive error is needed in the threshold problem. Bound
the density of the reference ensemble by compactness, then integrate the
product of marginal ratios. This avoids a sharp comparison theorem.
-/

open MeasureTheory Real

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]

private theorem tilt_bound {B : ℝ} (hn : 0 < n) (hb : ∀ x, Sharp.P n γ x ≤ B)
    {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ} (d : CircleData ν P ρ) :
    (∫ x, comparison n γ ρ x ∂Measure.pi (fun _ => ν)) ≤ B * (2 * π) ^ n := by
  let f := fun z => ρ z / (n / (2 * π))
  have hf (z) : 0 ≤ f z := div_nonneg (d.h0 z) (by positivity)
  have hp (x : Fin n → Circle) : 0 ≤ ∏ i, f (x i) :=
    Finset.prod_nonneg fun _ _ => hf _
  have hi := Integrable.fintype_prod (f := fun _ : Fin n => f) (μ := fun _ => ν)
    (fun _ => (d.density_integrable hn).div_const _)
  have hm : (∫ z, f z ∂ν) = 2 * π := by
    unfold f
    rw [integral_div, d.mass_eq]
    field_simp
  calc
    _ ≤ ∫ x, B * ∏ i, f (x i) ∂Measure.pi (fun _ : Fin n => ν) := by
      apply integral_mono_of_nonneg _ (hi.const_mul B)
      · exact ae_of_all _ fun x => mul_le_mul_of_nonneg_right (hb x) (hp x)
      · exact ae_of_all _ fun x => mul_nonneg (Sharp.P_nonneg n γ x) (hp x)
    _ = _ := by
      rw [integral_const_mul, integral_fintype_prod_eq_prod (fun _ : Fin n => f)]
      simp [hm]

/-- The relative entropy of the summed marginal is bounded by the joint
relative entropy plus a constant independent of the law. -/
theorem marginal_budget (ν : Measure Circle) [ν.IsHaarMeasure] (hn : 0 < n) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → marginal ν n ρ ≤ joint ν γ P + C := by
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Sharp.P_continuous n hγ).continuousOn
  have hB : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max B 1 * (2 * π) ^ n, by positivity, ?_⟩
  intro P ρ d
  obtain ⟨ht, hm⟩ := marginal_le_joint_add_log ν hγ hn d.hρ d.h0 d.hP d.hp
    d.hm d.h1 d.hE d.hH d.hS
  have hu (x) : Sharp.P n γ x ≤ max B 1 :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hb x (Set.mem_univ _)).trans (le_max_left _ _))
  exact hm.trans (add_le_add_right ((log_le_sub_one_of_pos ht).trans
    ((sub_le_self _ zero_le_one).trans (tilt_bound hn hu d))) _)

/-- The energy bound only requires a finite upper bound on the deficit. -/
theorem law_budget (ν : Measure Circle) [ν.IsHaarMeasure] (hn : 0 < n)
    (hγ : 0 < γ) (h1 : γ ≤ 1) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ →
      marginal ν n ρ - C ≤ joint ν γ P ∧
      (deficit ν γ P ρ ≤ A →
        joint ν γ P ≤ (∫ z, ρ z * circlePotential ν ρ z ∂ν) + C) := by
  obtain ⟨B, hB, bound⟩ := marginal_budget ν hn hγ.le
  have hp : 0 < (|A| + B) / γ := by positivity
  refine ⟨B + (|A| + B) / γ, add_pos hB hp, ?_⟩
  intro P ρ d
  have hm := bound _ _ d
  refine ⟨by linarith only [hm, hp], ?_⟩
  intro hf
  rw [deficit_eq ν γ hn] at hf
  have hmul := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h1)
  have he : joint ν γ P - (∫ z, ρ z * circlePotential ν ρ z ∂ν) ≤
      (|A| + B) / γ := by
    apply (le_div_iff₀ hγ).mpr
    linarith only [hf, hmul, le_abs_self A, mul_pos hγ hB]
  linarith only [he, hB]

end Thermal.Stability.Rate
