/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingNarrowSupport

@[expose] public section

/-!
# The narrow cut discards only incorrect counts and belt visits
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {γ c L δ : ℝ} {w : Window m}

theorem discard_belt_eq (m : ℕ) (δ : ℝ) :
    {y : Fin (m + 1) → Circle | ∃ i, y i ∈ beltG δ} = someIn (m + 1) (beltG δ) := by
  ext y
  simp only [someIn, mem_iUnion, mem_preimage, mem_ofPred_eq]

theorem discard_belt_measurable (m : ℕ) (δ : ℝ) :
    MeasurableSet {y : Fin (m + 1) → Circle | ∃ i, y i ∈ beltG δ} := by
  rw [discard_belt_eq]
  exact measurable_someIn _ (measurable_beltG δ)

/-- With the original count correct and every point inside one of the two
narrow caps, the original singleton must be the narrow singleton. -/
theorem discard_cover (s : Selected ν γ c L w) (hδ : δ ≤ 1 / 2) :
    (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ ⊆
      w.E ∪ {y : Fin (m + 1) → Circle | ∃ i, y i ∈ beltG δ} := by
  intro y hy
  by_cases he : y ∈ w.E
  · exact .inl he
  right
  by_contra h
  have hall (i) : y i ∈ Metric.ball (1 : Circle) δ ∨ y i ∈ Metric.ball (-1) δ :=
    not_not.mp fun hn => h ⟨i, hn⟩
  rw [Window.E, badCount_iff, not_not] at he
  obtain ⟨i, hi, hu⟩ := he
  apply hy
  apply mem_iUnion.mpr
  refine ⟨i, ?_, fun j => ?_⟩
  · rcases hall i with ha | hb
    · exact ha
    have ht := dist_triangle (1 : Circle) (y i) (-1)
    rw [opposite_distance, dist_comm (1 : Circle) (y i)] at ht
    linarith only [ht, s.ht.2, Metric.mem_ball.mp hi, Metric.mem_ball.mp hb, hδ]
  rcases hall (i.succAbove j) with ha | hb
  · exact (Fin.succAbove_ne i j (hu _ (Metric.mem_ball.mpr
      ((Metric.mem_ball.mp ha).trans_le (by linarith only [s.ht.1, hδ]))))).elim
  exact hb

/-- This form also applies to the weighted laws before normalization. -/
theorem discard_integral (s : Selected ν γ c L w) (hδ : δ ≤ 1 / 2)
    {f : (Fin (m + 1) → Circle) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hi : Integrable f (configBase ν (m + 1))) :
    (∫ y in (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ, f y ∂configBase ν (m + 1)) ≤
      (∫ y in w.E, f y ∂configBase ν (m + 1)) +
        ∫ y in {y : Fin (m + 1) → Circle | ∃ i, y i ∈ beltG δ}, f y ∂configBase ν (m + 1) := by
  have h := discard_belt_measurable m δ
  have ha := setIntegral_nonneg (μ := configBase ν (m + 1)) w.meas (fun y _ => hf y)
  have hb := setIntegral_nonneg (μ := configBase ν (m + 1)) h (fun y _ => hf y)
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg ha hb)).mp
  rw [ENNReal.ofReal_add ha hb, ← law_apply_real hf hi (narrow_union_measurable _ _).compl,
    ← law_apply_real hf hi w.meas, ← law_apply_real hf hi h]
  exact (measure_mono (discard_cover s hδ)).trans (measure_union_le _ _)

theorem discard_mass (s : Selected ν γ c L w) (hδ : δ ≤ 1 / 2) :
    (∫ y in (⋃ i : Fin (m + 1), narrowCap δ i)ᶜ, w.P y ∂configBase ν (m + 1)) ≤
      w.p + ∫ z in beltG δ, w.ρ z ∂ν := by
  have hi := Integrable.of_integral_ne_zero (s.data.h1.trans_ne one_ne_zero)
  have h := discard_integral s hδ s.data.hp hi
  rw [s.mass, discard_belt_eq] at h
  exact h.trans (add_le_add le_rfl (someIn_le (Nat.succ_pos m) s.data (measurable_beltG _)))

end Thermal.Stability.Rate.Leading
