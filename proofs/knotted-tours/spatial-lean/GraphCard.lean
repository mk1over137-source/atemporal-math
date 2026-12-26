/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import LatticeMixEvents
import LatticePeak

/-! # Counting distinct values and the classes determining them -/

open LatticeLimit MeasureTheory

namespace StraightTour

/-- The finite law has total mass one on the observed values. -/
private theorem sum_atoms {α : Type} [Fintype α] [Nonempty α] (f : α → ℤ) :
    ∑ k ∈ Finset.univ.image f, atom (finiteLaw f) k = 1 := by
  have hm : Set.MapsTo f (↑(Finset.univ : Finset α)) (↑(Finset.univ.image f)) :=
    fun _ hi => Finset.mem_image_of_mem f hi
  simp_rw [finiteLaw.atom_count]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise hm,
    Finset.card_univ, div_self (by positivity)]

/-- A uniform upper bound on the atoms forces this many distinct values. -/
theorem count_of_upper {α : Type} [Fintype α] [Nonempty α] (f : α → ℤ)
    {n : ℕ} {C : ℝ} (hn : 0 < n) (hu : largest (finiteLaw f) ≤ C / (n:ℝ)^2) :
    (n:ℝ)^2 ≤ C * (Finset.univ.image f).card := by
  have hb : BddAbove (Set.range (atom (finiteLaw f))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact measureReal_le_one
  have h : 1 ≤ ∑ _k ∈ Finset.univ.image f, C / (n:ℝ)^2 := by
    rw [← sum_atoms f]
    exact Finset.sum_le_sum fun k _ => (le_ciSup hb k).trans hu
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (by positivity),
    one_mul, mul_comm] at h
  exact h

/-- If a class determines the integer statistic, the same lower bound
applies to the number of classes, even in an infinite target space. -/
theorem count_of_factors {α β : Type} [Fintype α] [Nonempty α]
    (f : α → ℤ) (g : α → β) (h : ∀ x y, g x = g y → f x = f y)
    {n : ℕ} {C : ℝ} (hn : 0 < n) (hu : largest (finiteLaw f) ≤ C / (n:ℝ)^2) :
    (n:ℝ)^2 ≤ C * (Nat.card (Set.range g) : ℝ) := by
  classical
  have hf : Function.FactorsThrough f g := fun ⦃x y⦄ => h x y
  have hi : (Finset.univ.image f).card ≤ Nat.card (Set.range g) := by
    rw [← hf.extend_comp (fun _ => 0), ← Finset.image_image, ← Set.image_univ,
      ← Finset.coe_univ, ← Finset.coe_image, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact Finset.card_image_le
  have hp := count_of_upper f hn hu
  have hc : 0 ≤ C := by
    by_contra! hc
    exact (not_le.mpr (by positivity : (0:ℝ) < (n:ℝ)^2))
      (hp.trans (mul_nonpos_of_nonpos_of_nonneg hc.le (by positivity)))
  exact hp.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hc)

end StraightTour
