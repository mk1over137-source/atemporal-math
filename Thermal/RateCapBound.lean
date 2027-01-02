/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCoordinate

@[expose] public section

/-!
# A uniform bound for the selected product

Ties and coincident poles are allowed. A collision makes the full chord
product vanish, including when the collision occurs within the group.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m n : ℕ} {a b : ℂ}

theorem select_label (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (x : Fin (m + 1) → Circle) :
    ∃ i, crossProduct i a b 1 x ≤ 4 ^ m := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun k => distanceRatio a b (x k)) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  calc
    crossProduct i a b 1 x ≤ ∏ _j : Fin m, (4 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => rpow_nonneg (crossFactor_nonneg ..) _)
      intro j _
      have h : crossFactor a b (x i) (others i x j) ≤ 2 :=
        crossFactor_le_two ha hb (hi _ (Finset.mem_univ _))
      exact (rpow_le_rpow (crossFactor_nonneg ..) h (by norm_num : (0 : ℝ) ≤ 2 * 1)).trans
        (by norm_num)
    _ = _ := by simp

theorem collision_zero {x : Fin n → Circle} (hx : ¬Function.Injective x) :
    chordProduct x = 0 := by
  have h (i j : Fin n) (hij : i < j) (he : x i = x j) : chordProduct x = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij) (by rw [he, dist_self]))
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨i, j, he, hn⟩ := hx
  exact (lt_or_gt_of_ne hn).elim (fun hl => h i j hl he) (fun hl => h j i hl he.symm)

end Thermal.Stability.Rate
