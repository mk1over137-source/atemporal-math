/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateWiden

@[expose] public section

/-!
# An entire group near a pole

All coordinates of the shifted group are localized at once. No
independence between the members of this group is needed.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {m : ℕ} {d D γ : ℝ} {ν : Measure Circle}

/-- The group has every member within chord radius D of minus one. -/
def groupBall (m : ℕ) (D : ℝ) : Set (Fin m → Circle) :=
  {y | ∀ j, dist (y j) (-1) ≤ D}

theorem groupBall_measurable (m : ℕ) (D : ℝ) : MeasurableSet (groupBall m D) := by
  rw [groupBall, ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const

theorem not_groupBall (m : ℕ) (D : ℝ) :
    (groupBall m D)ᶜ = ⋃ j : Fin m, (fun y : Fin m → Circle => y j) ⁻¹' outside D := by
  ext y
  simp only [mem_compl_iff, groupBall, mem_ofPred_eq, mem_iUnion, mem_preimage, outside,
    not_forall, not_le]

theorem groupBall_lower (μ : Measure (Fin m → Circle)) [IsProbabilityMeasure μ] {r : ℝ}
    (h : ∀ j, (μ.map (fun y => y j)).real (outside D) ≤ r) :
    1 - m * r ≤ μ.real (groupBall m D) := by
  have he := measureReal_compl (μ := μ) (groupBall_measurable m D)
  rw [probReal_univ, not_groupBall] at he
  have ht : 1 - μ.real (groupBall m D) ≤ m * r := by
    rw [← he]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _j : Fin m, r := Finset.sum_le_sum fun j _ => by
        rw [← map_measureReal_apply (measurable_pi_apply j) (outside_measurable D)]
        exact h j
      _ = _ := by simp
  linarith

/-- The cap multiplier used for the matching examples. -/
def groupRadius (m : ℕ) : ℝ := 16 * m

theorem groupRadius_large (hm : 0 < m) : 16 ≤ groupRadius m := by
  have h : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold groupRadius
  linarith

theorem groupRadius_pos (hm : 0 < m) : 0 < groupRadius m :=
  lt_of_lt_of_le (by norm_num) (groupRadius_large hm)

variable [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)

include hν

theorem ensembleAt_cap (m : ℕ) (hd : 0 < d) (hg : d ≤ 1 / 2) (hD : 0 < D) (h : D ≤ 1)
    (hγ : 0 ≤ γ) :
    1 - m * (3 * d / D) ≤
      (law (Measure.pi fun _ => ν)
        (ensembleAt m γ (south_interior hd (by linarith)))).real (groupBall m D) := by
  have ha := south_interior hd (by linarith)
  let _ := ensembleAt_probability ν hν m hγ ha
  apply groupBall_lower
  intro j
  rw [ensembleAt_projection ν hν hγ ha j]
  exact poissonP_tail hν hd hg hD h

theorem groupBall_mass (hm : 0 < m) (hb : ‖south d‖ < 1)
    (h : groupRadius m * d ≤ 1) (hγ : 0 ≤ γ) :
    13 / 16 ≤
      (law (Measure.pi fun _ => ν)
        (ensembleAt m γ hb)).real (groupBall m (groupRadius m * d)) := by
  have hd : 0 < d := by
    rw [south, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hb
    linarith [le_abs_self (1 - d)]
  have hg : d ≤ 1 / 2 := by linarith [mul_le_mul_of_nonneg_right (groupRadius_large hm) hd.le]
  refine le_trans ?_ (ensembleAt_cap hν m hd hg (mul_pos (groupRadius_pos hm) hd) h hγ)
  unfold groupRadius
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply le_of_eq
  field_simp
  ring

end Thermal.Stability.Rate
