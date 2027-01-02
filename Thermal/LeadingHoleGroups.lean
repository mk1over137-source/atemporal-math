/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingHoleMass

@[expose] public section

/-!
# Conditional laws on the two narrow caps
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Hole


variable {ν : Measure Circle} {m : ℕ} {Q : (Fin (m + 1) → Circle) → ℝ} {u : Circle → ℝ}
  {δ γ : ℝ}

theorem one_label (hδ : δ < 1 / 2) {y : Fin (m + 1) → Circle}
    (hy : y ∈ ⋃ i, narrowCap δ i) : y ∈ countSet (m + 1) 1 (northCap δ) := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  apply count_one_iff.mpr
  refine ⟨i, Metric.mem_ball.mpr hi.1, ?_⟩
  intro j hj
  by_contra h
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
  exact separate hδ hj (Metric.mem_ball.mpr (hi.2 k))

theorem left_support (ν : Measure Circle) (u : Circle → ℝ) (δ : ℝ) :
    ∀ᵐ z ∂ν.restrict (northCap δ)ᶜ, (northCap δ).indicator u z = 0 :=
  (ae_restrict_mem measurableSet_ball.compl).mono fun _ hz => Set.indicator_of_notMem hz _

theorem right_support (d : CircleData ν Q u)
    (hs : ∀ᵐ y ∂configBase ν (m + 1), Q y ≠ 0 → y ∈ ⋃ i, narrowCap δ i) :
    ∀ᵐ z ∂ν.restrict (southCap δ)ᶜ, (northCap δ)ᶜ.indicator u z = 0 := by
  have he : ∀ᵐ z ∂law ν u, z ∈ northCap δ ∪ southCap δ := by
    have hm : intensity ν Q = law ν u := d.hm
    rw [← hm, intensity, ← Measure.sum_fintype, Measure.ae_sum_iff]
    intro i
    apply (ae_map_iff (measurable_pi_apply i).aemeasurable
      (measurableSet_ball.union measurableSet_ball)).mpr
    rw [law, ae_withDensity_iff d.hP.ennreal_ofReal]
    filter_upwards [hs] with y hy hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hy (ne_of_gt (ENNReal.ofReal_pos.mp
      (pos_iff_ne_zero.mpr hq))))
    by_cases h : i = j
    · subst i
      exact Or.inl (Metric.mem_ball.mpr hj.1)
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    exact Or.inr (Metric.mem_ball.mpr (hj.2 k))
  rw [law, ae_withDensity_iff d.hρ.ennreal_ofReal] at he
  apply (ae_restrict_iff' measurableSet_ball.compl).mpr
  filter_upwards [he] with z hz hs'
  by_cases h : z ∈ (northCap δ)ᶜ
  · rw [Set.indicator_of_mem h]
    refine le_antisymm (le_of_not_gt fun hp => ?_) (d.h0 _)
    exact hs' ((hz (ENNReal.ofReal_pos.mpr hp).ne').resolve_left h)
  exact Set.indicator_of_notMem h _

theorem groups [ν.IsHaarMeasure] (hm : 0 < m) (hδ : δ < 1 / 2)
    (hγ : 0 ≤ γ) (d : CircleData ν Q u)
    (hs : ∀ᵐ y ∂configBase ν (m + 1), Q y ≠ 0 → y ∈ ⋃ i, narrowCap δ i) :
    ∃ (f : (Fin 1 → Circle) → ℝ) (g : (Fin m → Circle) → ℝ),
      CircleData ν f ((northCap δ).indicator u) ∧ CircleData ν g ((northCap δ)ᶜ.indicator u) ∧
      threshold (m + 1) γ + deficit ν γ f ((northCap δ).indicator u) +
        deficit ν γ g ((northCap δ)ᶜ.indicator u) -
        2 * γ * restrictedCost (law ν u) (northCap δ) ≤ deficit ν γ Q u := by
  have hc := hs.mono fun _ h hq => one_label hδ (h hq)
  have hu := shifted_bound (Nat.add_comm m 1) one_pos hm measurableSet_ball hγ d hc
  have he := splitCost_one_left (m + 1) γ
  rw [Nat.add_sub_cancel] at he
  rw [he] at hu
  exact hu

end Thermal.Stability.Rate.Leading.Hole
