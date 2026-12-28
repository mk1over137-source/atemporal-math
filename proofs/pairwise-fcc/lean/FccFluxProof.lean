module

public import FccStack
import Mathlib.Tactic.NormNum

/-!
P15. Reversing ordered neighbour pairs follows the reindexing in Tau Ceti's
`SimpleGraph.sum_sum_neighborFinset` (Finite.lean, revision 0866f4ca).
Here the neighbourhoods are arbitrary finsets closed in X. After cancellation
on X, only vertices outside G need a degree bound.
-/

public section

namespace Fcc

private theorem sum_flux_eq_zero {X : Finset Point} {N : Point → Finset Point} (H : Point → ℝ)
    (hN : ∀ x ∈ X, N x ⊆ X) (hsym : ∀ x ∈ X, ∀ y ∈ X, y ∈ N x ↔ x ∈ N y) :
    ∑ x ∈ X, flux N H x = 0 := by
  have swap : ∀ x y, x ∈ X ∧ y ∈ N x ↔ x ∈ N y ∧ y ∈ X := by
    intro x y
    constructor
    · rintro ⟨hx, hy⟩
      have hyX := hN x hx hy
      exact ⟨(hsym x hx y hyX).mp hy, hyX⟩
    · rintro ⟨hx, hy⟩
      have hxX := hN y hy hx
      exact ⟨hxX, (hsym y hy x hxX).mp hx⟩
  simp only [flux, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Finset.sum_comm' (f := fun _ y => H y) swap)

private theorem abs_flux_le_card {N : Point → Finset Point} {H : Point → ℝ} {x : Point}
    (hx : H x ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ y ∈ N x, H y ∈ Set.Icc (0 : ℝ) 1) :
    |flux N H x| ≤ ((N x).card : ℝ) := by
  have hdiff : ∀ y ∈ N x, |H y - H x| ≤ 1 := by
    intro y h
    obtain ⟨h₀, h₁⟩ := hy y h
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ hx.1).trans h₁, (sub_le_self _ h₀).trans hx.2⟩
  refine (Finset.abs_sum_le_sum_abs (fun y => H y - H x) (N x)).trans ?_
  simpa using Finset.sum_le_card_nsmul (N x) _ 1 hdiff

/-- P15. Each excluded vertex contributes at most twelve units of absolute flux,
and the stacking identity divides the aggregate flux by three. -/
theorem discrepancy : discrepancyClaim := by
  intro X G N H m hG hN hsym hdeg hH hm
  have balance := Finset.sum_sdiff_eq_sub (f := flux N H) hG
  rw [sum_flux_eq_zero H hN hsym, zero_sub] at balance
  have bound : ∀ x ∈ X \ G, |flux N H x| ≤ 12 := by
    intro x hx
    have hxX := (Finset.mem_sdiff.mp hx).1
    refine (abs_flux_le_card (hH x hxX) (fun y hy => hH y (hN x hxX hy))).trans ?_
    exact_mod_cast hdeg x hx
  rw [Finset.sum_congr rfl hm, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_sub_cancel_left, ← Finset.sum_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 3), ← abs_neg, ← balance]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 12 bound).trans ?_
  rw [nsmul_eq_mul, mul_comm 4, mul_assoc]
  norm_num

end Fcc
