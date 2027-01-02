/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAffinity

@[expose] public section

/-!
# A product dominating each labelled branch

Use the supremum of the unshifted ensemble density. Dependence of
its coordinates is absorbed by a constant independent of the poles.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set Mobius

variable {m n : ℕ} {a b : ℂ} {γ : ℝ}

/-- Assign the singleton parameter at just one position. -/
def labelled (i : Fin n) (a b : ℂ) (j : Fin n) := if j = i then a else b

theorem labelled_inside (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i j : Fin n) :
    ‖labelled i a b j‖ < 1 := by
  unfold labelled
  split <;> assumption

/-- Independent-coordinate density with the same one-point projections. -/
def independent (i : Fin n) (a b : ℂ) (x : Fin n → Circle) :=
  ∏ j, poissonP (labelled i a b j) (x j)

theorem independent_pos (i : Fin n) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (x : Fin n → Circle) :
    0 < independent i a b x :=
  Finset.prod_pos fun _ _ => poissonP_pos (labelled_inside ha hb _ _) _

theorem independent_continuous (i : Fin n) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Continuous (independent i a b) :=
  continuous_finsetProd _ fun j _ =>
    (poissonP_continuous (labelled_inside ha hb i j)).comp (continuous_apply j)

theorem independent_split (i : Fin (m + 1)) (a b : ℂ) (x : Fin (m + 1) → Circle) :
    independent i a b x = poissonP a (x i) * ∏ j, poissonP b (others i x j) := by
  rw [independent, Fin.prod_univ_succAbove _ i]
  simp [labelled, others, Fin.succAbove_ne]

theorem jac_as_product (b : ℂ) (y : Fin m → Circle) :
    jac b y = (2 * π) ^ m * ∏ j, poissonP b (y j) := by
  simp only [poissonP, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow, jac]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_pi_pos.ne'), one_mul]

theorem ensemble_cap (m : ℕ) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℂ) (hb : ‖b‖ < 1) (y : Fin m → Circle),
      ensembleAt m γ hb y ≤ C * ∏ j, poissonP b (y j) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Sharp.P_continuous m hγ).continuousOn
  refine ⟨(2 * π) ^ m * (|B| + 1), by positivity, ?_⟩
  intro b hb y
  have hp := hB (shifts hb y) (mem_univ _)
  have hu : Sharp.P m γ (shifts hb y) ≤ |B| + 1 :=
    (le_abs_self _).trans (hp.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)))
  refine (mul_le_mul_of_nonneg_left hu (jac_pos hb y).le).trans_eq ?_
  rw [jac_as_product]
  ring

theorem joint_cap (m : ℕ) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℂ) (hb : ‖b‖ < 1), ‖a‖ < 1 →
      ∀ (i : Fin (m + 1)) (x : Fin (m + 1) → Circle), joint i a hb γ x ≤ C * independent i a b x := by
  obtain ⟨C, hC, h⟩ := ensemble_cap m hγ
  refine ⟨C, hC, ?_⟩
  intro a b hb ha i x
  rw [independent_split, mul_left_comm C, joint]
  exact mul_le_mul_of_nonneg_left (h b hb _) (poissonP_pos ha _).le

end Thermal.Stability.Rate
