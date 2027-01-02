/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillTilt

@[expose] public section

/-!
# Disjoint tests for a unique exiting coordinate
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {n : ℕ} {I : Set Circle} {u R : Circle → ℝ}

/-- A label outside the allowed set. -/
def out (I : Set Circle) := Iᶜ.indicator (fun _ => (1 : ℝ))

/-- A label retained in the common part on the allowed set. -/
def stay (I : Set Circle) (u R : Circle → ℝ) := I.indicator (keep u R)

/-- Choose i as the only exiting label. -/
def single (I : Set Circle) (u R : Circle → ℝ) (i : Fin n) (y : Fin n → Circle) :=
  ∏ j, if j = i then out I (y j) else stay I u R (y j)

theorem out_nonneg (I : Set Circle) (z : Circle) : 0 ≤ out I z :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem out_le (I : Set Circle) (z : Circle) : out I z ≤ 1 :=
  Set.indicator_le_self' (fun _ _ => zero_le_one) _

theorem stay_range (I : Set Circle) (hu : ∀ z, 0 ≤ u z) (hp : ∀ z, 0 < R z) (z : Circle) :
    stay I u R z ∈ Icc (0 : ℝ) 1 := by
  by_cases h : z ∈ I
  · rw [stay, Set.indicator_of_mem h]
    exact keep_range hu hp z
  rw [stay, Set.indicator_of_notMem h]
  exact ⟨le_rfl, zero_le_one⟩

theorem single_le (I : Set Circle) (hu : ∀ z, 0 ≤ u z) (hp : ∀ z, 0 < R z)
    (i : Fin n) (y : Fin n → Circle) : single I u R i y ≤ out I (y i) := by
  rw [single, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  apply mul_le_of_le_one_right (out_nonneg _ _)
  rw [← Finset.prod_const_one (s := Finset.univ.erase i)]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    exact (stay_range I hu hp _).1
  intro j hj
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  exact (stay_range I hu hp _).2

private theorem exit_choice (hu : ∀ z, 0 ≤ u z) (hp : ∀ z, 0 < R z)
    {y : Fin n → Circle} {i : Fin n} (hi : y i ∉ I) :
    single I u R i y ≤ ∏ j, keep (extend I u R) R (y j) := by
  apply Finset.prod_le_prod₀
  · intro j _
    split
    · exact out_nonneg _ _
    exact (stay_range I hu hp _).1
  intro j _
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl, keep, extend, Set.indicator_of_mem (mem_compl hi)]
    refine (out_le I _).trans (le_min le_rfl ?_)
    rw [le_div_iff₀ (hp _), one_mul]
    exact le_add_of_nonneg_left (hu _)
  rw [ite_eq_right he, stay]
  by_cases hj : y j ∈ I
  · rw [Set.indicator_of_mem hj]
    simp only [keep, extend, Set.indicator_of_notMem (notMem_compl_iff.mpr hj), add_zero, le_refl]
  rw [Set.indicator_of_notMem hj]
  exact (keep_range (fun z => add_nonneg (hu z)
    (Set.indicator_nonneg (fun _ _ => (hp _).le) z)) hp _).1

theorem single_sum (I : Set Circle) (hu : ∀ z, 0 ≤ u z) (hp : ∀ z, 0 < R z)
    (y : Fin n → Circle) :
    (∑ i, single I u R i y) ≤ (inside n I)ᶜ.indicator
      (fun z => ∏ j, keep (extend I u R) R (z j)) y := by
  by_cases hy : y ∈ inside n I
  · rw [Set.indicator_of_notMem (notMem_compl_iff.mpr hy)]
    apply Finset.sum_nonpos
    intro i _
    refine (single_le I hu hp i y).trans_eq ?_
    rw [out, Set.indicator_of_notMem (notMem_compl_iff.mpr (hy i))]
  rw [Set.indicator_of_mem (mem_compl hy)]
  change ¬∀ i, y i ∈ I at hy
  obtain ⟨i, hi⟩ := not_forall.mp hy
  rw [Finset.sum_eq_single i]
  · exact exit_choice hu hp hi
  · intro j _ hji
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [ite_eq_right hji.symm, stay, Set.indicator_of_notMem hi])
  simp

end Thermal.Stability.Rate.Leading.Fill
