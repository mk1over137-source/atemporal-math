/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialSlack
public import Thermal.LeadingOverflow

@[expose] public section

/-!
# Support after retaining only narrow assignments
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {δ q : ℝ}
    {P : (Fin (m + 1) → Circle) → ℝ} {ρ u : Circle → ℝ}

theorem narrow_union_measurable (m : ℕ) (δ : ℝ) :
    MeasurableSet (⋃ i : Fin (m + 1), narrowCap δ i) :=
  MeasurableSet.iUnion (narrowCap_measurable δ)

theorem narrow_off_belt {y : Fin (m + 1) → Circle} (hy : y ∈ ⋃ i, narrowCap δ i)
    (l : Fin (m + 1)) : y l ∉ beltG δ := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  by_cases h : l = i
  · subst l
    exact fun e => e (.inl (Metric.mem_ball.mpr hi.1))
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  exact fun e => e (.inr (Metric.mem_ball.mpr (hi.2 j)))

theorem narrow_law_support (d : CircleData ν P ρ)
    (he : (∫ y in (⋃ i, narrowCap δ i)ᶜ, P y ∂configBase ν (m + 1)) = q)
    (du : CircleData ν (retained q (⋃ i, narrowCap δ i)ᶜ P) u) :
    ∀ᵐ z ∂law ν u, z ∉ beltG δ := by
  let Q := retained q (⋃ i, narrowCap δ i)ᶜ P
  have hs := retained_support d (narrow_union_measurable _ _).compl he
  have hm : intensity ν Q = law ν u := du.hm
  rw [← hm, intensity, ← Measure.sum_fintype, Measure.ae_sum_iff]
  intro i
  apply (ae_map_iff (measurable_pi_apply i).aemeasurable (measurable_beltG δ).compl).mpr
  unfold Q
  rw [law, ae_withDensity_iff du.hP.ennreal_ofReal]
  filter_upwards [hs] with y hy hq
  have hh := hy (ne_of_gt (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hq)))
  rw [compl_compl] at hh
  exact narrow_off_belt hh i

/-- Every representative of the retained intensity vanishes almost everywhere
on the belt. This also covers the convention of retaining the original law
when the exception is null. -/
theorem narrow_support (d : CircleData ν P ρ)
    (he : (∫ y in (⋃ i, narrowCap δ i)ᶜ, P y ∂configBase ν (m + 1)) = q)
    (du : CircleData ν (retained q (⋃ i, narrowCap δ i)ᶜ P) u) :
    ∀ᵐ z ∂ν, z ∈ beltG δ → u z = 0 := by
  have h := narrow_law_support d he du
  rw [law, ae_withDensity_iff du.hρ.ennreal_ofReal] at h
  filter_upwards [h] with z hz hb
  exact le_antisymm (le_of_not_gt fun hu => hz (ENNReal.ofReal_pos.mpr hu).ne' hb) (du.h0 _)

end Thermal.Stability.Rate.Leading
