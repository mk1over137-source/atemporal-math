/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapZeroMass

@[expose] public section

/-!
# Aligning all placements of two labels

The cardinality factor comes from the finite label set. Reordering is
used only for the symmetric comparison weight.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

variable {l : ℕ}

/-- Prefix a single coordinate. -/
def prepend (u : Circle) (x : Fin l → Circle) : Fin (l + 1) → Circle :=
  Fin.cons u x

theorem prepend_first (u : Circle) (x : Fin l → Circle) : prepend u x 0 = u := rfl

theorem prepend_rest (u : Circle) (x : Fin l → Circle) : others 0 (prepend u x) = x := by
  funext j
  rw [others_zero, prepend, Fin.cons_succ]

/-- The two chosen positions first, followed by the remaining block. -/
def stack (u : Fin 2 → Circle) (v : Fin l → Circle) : Fin (l + 2) → Circle :=
  prepend (u 0) (prepend (u 1) v)

private def stacking (l : ℕ) : Fin 2 ⊕ Fin l ≃ Fin (l + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 l))

private theorem stack_left (u : Fin 2 → Circle) (v : Fin l → Circle) (i : Fin 2) :
    stack u v (stacking l (Sum.inl i)) = u i := by
  fin_cases i <;> rfl

private theorem stack_right (u : Fin 2 → Circle) (v : Fin l → Circle) (j : Fin l) :
    stack u v (stacking l (Sum.inr j)) = v j := by
  have he : stacking l (Sum.inr j) = j.succ.succ := by
    ext
    simp [stacking]
  rw [he, stack, prepend, Fin.cons_succ, prepend, Fin.cons_succ]

theorem stack_injective {u : Fin 2 → Circle} {v : Fin l → Circle}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (h : ∀ i j, u i ≠ v j) : Function.Injective (stack u v) := by
  intro i j
  obtain ⟨x, rfl⟩ := (stacking l).surjective i
  obtain ⟨y, rfl⟩ := (stacking l).surjective j
  cases x with
  | inl i =>
    cases y with
    | inl j => rw [stack_left, stack_left]; exact fun he => by rw [hu he]
    | inr j => rw [stack_left, stack_right]; exact fun he => (h i j he).elim
  | inr i =>
    cases y with
    | inl j => rw [stack_right, stack_left]; exact fun he => (h j i he.symm).elim
    | inr j => rw [stack_right, stack_right]; exact fun he => by rw [hv he]

private theorem perm_reference (ν : Measure Circle) (m : ℕ) (a : ℂ) (γ : ℝ)
    (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → Circle) :
    reference ν m a γ (x ∘ σ) = reference ν m a γ x := by
  have h (f : Circle → ℝ) :
      (∏ i, f (x (σ i))) = ∏ i, f (x i) := Equiv.prod_comp σ (fun i => f (x i))
  rw [reference, reference, weight, weight, Angle.chordProduct_perm]
  simp only [Function.comp_apply]
  rw [h (fun z => exp (2 * γ * circlePotential ν (pool m a (-a)) z) *
    pool m a (-a) z ^ (1 - γ))]

/-- Restrict each aligned block to its own side. -/
def splitSet (l : ℕ) (I : Set Circle) : Set ((Fin 2 → Circle) × (Fin l → Circle)) :=
  {z | (∀ i, z.1 i ∈ I) ∧ (∀ j, z.2 j ∈ Iᶜ)}

variable (h : l + 2 = 2 + l) (s : Label (l + 2) 2)

private theorem align_iff (I : Set Circle) (x : Fin (l + 2) → Circle) :
    x ∈ cell I s.val ↔ align h s x ∈ splitSet l I := by
  rw [mem_cell]
  change _ ↔ (∀ i, (align h s x).1 i ∈ I) ∧ (∀ j, (align h s x).2 j ∈ Iᶜ)
  simp only [(align_coordinates h s x).1, (align_coordinates h s x).2, mem_compl_iff]
  constructor
  · intro hx
    exact ⟨fun i => (hx _).mpr (labelOrder_inl h s i),
      fun j hj => labelOrder_inr h s j ((hx _).mp hj)⟩
  rintro ⟨hu, hv⟩ i
  obtain ⟨i | j, rfl⟩ := (labelOrder h s).surjective i
  · exact iff_of_true (hu i) (labelOrder_inl h s i)
  · exact iff_of_false (hv j) (labelOrder_inr h s j)

private theorem align_perm (x : Fin (l + 2) → Circle) :
    stack (align h s x).1 (align h s x).2 =
      x ∘ ((stacking l).symm.trans (labelOrder h s)) := by
  funext j
  obtain ⟨i | i, rfl⟩ := (stacking l).surjective j
  · rw [stack_left, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (align_coordinates h s x).1 i
  · rw [stack_right, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (align_coordinates h s x).2 i

theorem sector_stack (ν : Measure Circle) (a : ℂ) (γ : ℝ) (I : Set Circle) :
    sectorTerm h I s (reference ν (l + 1) a γ) =
      (splitSet l I).indicator fun z => reference ν (l + 1) a γ (stack z.1 z.2) := by
  funext z
  obtain ⟨x, rfl⟩ := (align h s).surjective z
  rw [sectorTerm, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  by_cases hx : x ∈ cell I s.val
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((align_iff h s I x).mp hx),
      align_perm h s, perm_reference]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (align_iff h s I x).mpr hx)]

end Thermal.Stability.Rate.Leading.Cap
