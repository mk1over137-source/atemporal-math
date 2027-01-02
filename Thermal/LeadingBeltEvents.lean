/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltProfiles

@[expose] public section

/-!
# Index single-belt configurations by two labels

The first label i designates the singleton assignment. The second l
designates the unique coordinate in the belt. The diagonal l=i and
off-diagonal l≠i encode the two kinds of events.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {m n : ℕ} {δ : ℝ} {i l i' l' : Fin n} {y : Fin n → Circle}

/-- Pole assigned to the indicated coordinate. -/
def signAt (i j : Fin n) : Circle := if j = i then 1 else -1

/-- The marked coordinate is in the belt and all others are in their caps. -/
def marked (i l : Fin n) (δ : ℝ) : Set (Fin n → Circle) :=
  {y | y l ∈ beltG δ ∧ ∀ j, j ≠ l → dist (y j) (signAt i j) < δ}

theorem marked_meas (i l : Fin n) (δ : ℝ) : MeasurableSet (marked i l δ) := by
  unfold marked
  simp only [ofPred_and, ofPred_forall]
  refine (((closed_belt δ).measurableSet.preimage (measurable_pi_apply l))).inter ?_
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_pi_apply j).dist measurable_const) measurable_const

theorem mark_unique (h : y ∈ marked i l δ) (h' : y ∈ marked i' l' δ) : l = l' := by
  by_contra hn
  have hb := h'.2 l hn
  obtain ⟨ha,hc⟩ := belt_dist h.1
  unfold signAt at hb
  split at hb
  · exact hb.not_ge ha
  exact hb.not_ge hc

theorem poles_apart : dist (1 : Circle) (-1) = 2 := by
  have h := antipodal_squares 1 1
  rw [dist_self] at h
  nlinarith [dist_nonneg (x := (1 : Circle)) (y := -1)]

private theorem assignment_unique (hδ : δ ≤ 1) (h : y ∈ marked i l δ) (h' : y ∈ marked i' l δ)
    (hn : i ≠ l) : i = i' := by
  by_contra hi
  have ha := h.2 i hn
  have hb := h'.2 i hn
  rw [signAt, ite_eq_left rfl, dist_comm] at ha
  rw [signAt, ite_eq_right hi] at hb
  linarith [dist_triangle (1 : Circle) (y i) (-1), poles_apart]

theorem marked_disjoint (hδ : δ ≤ 1) :
    Pairwise (Function.onFun Disjoint
      (fun p : Fin n × Fin n => marked p.1 p.2 δ)) := by
  rintro ⟨i,l⟩ ⟨j,r⟩ hne
  refine Set.disjoint_left.mpr fun y h h' => ?_
  change y ∈ marked i l δ at h
  change y ∈ marked j r δ at h'
  have he := mark_unique h h'
  subst r
  have hij : i = j := by
    by_cases hi : i = l
    · by_cases hj : j = l
      · exact hi.trans hj.symm
      exact (assignment_unique hδ h' h hj).symm
    exact assignment_unique hδ h h' hi
  exact hne (Prod.ext hij rfl)

theorem marked_diagonal (i : Fin (m + 1)) (δ : ℝ) : marked i i δ = beltA δ i := by
  ext y
  refine and_congr_right fun _ => ⟨fun h j => ?_, fun h j hj => ?_⟩
  · simpa only [signAt, ite_eq_right (i.succAbove_ne j), Metric.mem_ball, others] using
      h (i.succAbove j) (i.succAbove_ne j)
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  simpa only [signAt, ite_eq_right (i.succAbove_ne k), Metric.mem_ball, others] using h k

theorem marked_other (i : Fin (m + 1)) (r : Fin m) (δ : ℝ) :
    marked i (i.succAbove r) δ = beltC δ i r := by
  ext y
  constructor
  · rintro ⟨hg,h⟩
    have hi := h i (i.succAbove_ne r).symm
    rw [signAt, ite_eq_left rfl] at hi
    refine ⟨Metric.mem_ball.mpr hi, hg, fun j hj => ?_⟩
    have he := h (i.succAbove j) (Fin.succAbove_right_injective.ne hj)
    simpa only [signAt, ite_eq_right (i.succAbove_ne j), Metric.mem_ball, others] using he
  rintro ⟨hi,hg,h⟩
  refine ⟨hg, fun j hj => ?_⟩
  by_cases he : j = i
  · subst j
    rw [signAt, ite_eq_left rfl]
    exact Metric.mem_ball.mp hi
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
  simpa only [signAt, ite_eq_right (i.succAbove_ne k), Metric.mem_ball, others] using
    h k (fun hk => hj (congrArg i.succAbove hk))

theorem belt_union (m : ℕ) (δ : ℝ) :
    beltE m δ = ⋃ p : Fin (m + 1) × Fin (m + 1), marked p.1 p.2 δ := by
  ext y
  simp only [beltE, mem_union, mem_iUnion]
  constructor
  · rintro (⟨i,h⟩ | ⟨i,r,h⟩)
    · exact ⟨(i,i), (marked_diagonal i δ).symm ▸ h⟩
    exact ⟨(i,i.succAbove r), (marked_other i r δ).symm ▸ h⟩
  rintro ⟨⟨i,l⟩,h⟩
  change y ∈ marked i l δ at h
  by_cases he : l = i
  · subst l
    exact Or.inl ⟨i, (marked_diagonal i δ) ▸ h⟩
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq he
  exact Or.inr ⟨i, r, (marked_other i r δ) ▸ h⟩

theorem belt_integral {ν : Measure Circle} (hδ : δ ≤ 1)
    {f : (Fin (m + 1) → Circle) → ℝ} (hf : Integrable f (configBase ν (m + 1))) :
    (∫ y in beltE m δ, f y ∂configBase ν (m + 1)) =
      ∑ i, ∑ l, ∫ y in marked i l δ, f y ∂configBase ν (m + 1) := by
  have h := integral_iUnion_fintype (μ := configBase ν (m + 1)) (f := f)
    (s := fun p : Fin (m + 1) × Fin (m + 1) => marked p.1 p.2 δ)
    (fun p => marked_meas p.1 p.2 δ) (marked_disjoint hδ) (fun _ => hf.integrableOn)
  rw [Fintype.sum_prod_type] at h
  rw [belt_union]
  exact h

end Thermal.Stability.Rate.Leading.Belt
