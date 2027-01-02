/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateInteraction

@[expose] public section

/-!
# Equivalent finite integral conditions for the circle law
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure] {P : (Fin n → Circle) → ℝ}

variable {γ : ℝ} {ρ : Circle → ℝ}

theorem block_iff_ratio (hγ : 0 ≤ γ) (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (h1 : (∫ x, P x ∂configBase ν n) = 1) :
    BlockLaw (configBase ν n) P ↔
      Integrable (fun x => P x * log (P x / Sharp.P n γ x)) (configBase ν n) := by
  constructor
  · intro d
    exact (joint_eq_integral ν γ h1 d.ent d.interaction).1
  intro hk
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  obtain ⟨C, hc⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Sharp.P_continuous n hγ).continuousOn
  have hb (x) : Sharp.P n γ x ≤ C :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hc x (Set.mem_univ _))
  have hq : ∀ᵐ x ∂configBase ν n, 0 < Sharp.P n γ x := by
    let _ := Weighted.haar_nullSingleton ν
    filter_upwards [distinct_ae ν] with x hx
    have := chordProduct_pos hx
    unfold Sharp.P
    positivity
  exact ⟨hP, hp, h1, raw_of_ratio hp hi hq hb hk⟩

theorem data_iff_block (hn : 0 < n) (hr : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z)
    (hm : intensity ν P = law ν ρ) :
    CircleData ν P ρ ↔ BlockLaw (configBase ν n) P := by
  refine ⟨fun d => ⟨d.hP, d.hp, d.h1, d.hE⟩, ?_⟩
  intro d
  exact block_data d (d.profile hn hr h0 hm) hm d.interaction

theorem data_iff_ratio (hn : 0 < n) (hγ : 0 ≤ γ) (hr : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z)
    (hm : intensity ν P = law ν ρ) (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (h1 : (∫ x, P x ∂configBase ν n) = 1) :
    CircleData ν P ρ ↔
      Integrable (fun x => P x * log (P x / Sharp.P n γ x)) (configBase ν n) :=
  (data_iff_block hn hr h0 hm).trans (block_iff_ratio hγ hP hp h1)

end Thermal.Stability.Rate
