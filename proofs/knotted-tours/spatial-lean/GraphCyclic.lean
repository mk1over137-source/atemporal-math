/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import LatticeMix
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Perm

/-! # Uniform cyclic tours from labelled permutations -/

open Equiv LatticeLimit MeasureTheory
open scoped BigOperators

namespace StraightTour

/-- A cyclic ordering is represented by its unique labelling starting at vertex zero. -/
abbrev Cyclic (n : ℕ) [NeZero n] := {ω : Perm (Fin n) // ω 0 = 0}

variable {n : ℕ} [NeZero n]

instance cyclic_nonempty : Nonempty (Cyclic n) := ⟨⟨1, rfl⟩⟩

/-- Restore the starting offset. In the inverse map, the position of
vertex zero determines the shift back to the canonical representative. -/
def cyclicEquiv (n : ℕ) [NeZero n] : Cyclic n × Fin n ≃ Perm (Fin n) where
  toFun p := (Equiv.addRight p.2).trans p.1.val
  invFun ω := (⟨(Equiv.addRight (ω.symm 0)).trans ω,by
    change ω (0 + ω.symm 0) = 0
    simp⟩, -(ω.symm 0))
  left_inv := by
    rintro ⟨ω,k⟩
    have h : ω.val.symm 0 = 0 := ω.val.symm_apply_eq.mpr ω.property.symm
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      change ω.val (i + (ω.val.symm 0 + -k) + k) = ω.val i
      simp [h]
    · change -(ω.val.symm 0 + -k) = k
      simp [h]
  right_inv := by
    intro ω
    apply Equiv.ext
    intro i
    change ω (i + -ω.symm 0 + ω.symm 0) = ω i
    simp

/-- There are exactly (n-1)! oriented cyclic tours on n labelled vertices. -/
theorem cyclic_card (n : ℕ) [NeZero n] : Fintype.card (Cyclic n) = (n-1).factorial := by
  have h := Fintype.card_congr (cyclicEquiv n)
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin] at h
  apply Nat.mul_right_cancel (NeZero.pos n)
  rw [h,Nat.mul_comm,Nat.mul_factorial_pred (NeZero.ne n)]

private theorem finite_event {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℤ) (s : Set ℤ) :
    (finiteLaw f : Measure ℤ).real s = 𝔼 i, s.indicator (1 : ℤ → ℝ) (f i) := by
  rw [← integral_indicator_one s.to_countable.measurableSet,finiteLaw.integral,smul_eq_mul,
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

/-- A rotation-invariant statistic has exactly the same law on a uniform
permutation and on a uniform cyclic ordering. -/
theorem cyclic_law (f : Perm (Fin n) → ℤ)
    (h : ∀ (ω : Perm (Fin n)) (k : Fin n), f ((Equiv.addRight k).trans ω) = f ω) :
    finiteLaw f = finiteLaw (fun ω : Cyclic n => f ω.val) := by
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s _ => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def,← measureReal_def,finite_event,finite_event]
  let g := fun ω : Cyclic n => s.indicator (1 : ℤ → ℝ) (f ω.val)
  symm
  calc
    _ = 𝔼 z : Cyclic n × Fin n, g z.1 := by
      rw [← Finset.univ_product_univ,Finset.expect_product]
      simp only [Fintype.expect_const,g]
    _ = _ := by
      apply Fintype.expect_equiv (cyclicEquiv n)
      intro z
      change g z.1 = s.indicator (1 : ℤ → ℝ) (f ((Equiv.addRight z.2).trans z.1.val))
      rw [h]

end StraightTour
