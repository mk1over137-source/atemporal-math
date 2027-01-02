/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCommon
public import Thermal.LeadingCapOff

@[expose] public section

/-!
# Freezing the comparison exponent below the limiting temperature exponent

The ratio of each assigned Poisson density to the full pool is at most one.
This allows a fixed exponent for the comparison, even along a sequence
crossing the transition.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {a : ℂ} {γ h : ℝ}

private theorem tilted_order {s : Circle → ℝ} {u : ℂ} {z : Circle}
    (hu : ‖u‖ < 1) (hp : poissonP u z ≤ s z) (hh : h ≤ γ) :
    tilted γ s u z ≤ tilted h s u z := by
  have hq := poissonP_pos hu z
  have hs := hq.trans_le hp
  have he (r : ℝ) : tilted r s u z = (poissonP u z / s z) ^ r * s z := by
    rw [tilted, div_rpow hq.le hs.le, rpow_sub hs, rpow_one]
    ring
  rw [he, he]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_ge (div_pos hq hs) ((div_le_one hs).mpr hp) hh) hs.le

theorem assigned_order (hm : 0 < m) (ha : ‖a‖ < 1) (hh : h ≤ γ)
    (i : Fin (m + 1)) (z : Fin (m + 1) → Circle) :
    assigned γ (pool m a (-a)) i a (-a) z ≤ assigned h (pool m a (-a)) i a (-a) z := by
  have hp (u) := (pool_pos m ha (opposite ha) u).le
  refine Finset.prod_le_prod₀
    (fun _ _ => tilted_nonneg γ hp (labelled_inside ha (opposite ha) _ _) _) ?_
  intro j _
  apply tilted_order (labelled_inside ha (opposite ha) i j) _ hh
  rw [pool_eq, labelled]
  have hq := (poissonP_pos (opposite ha) (z j)).le
  split
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hq)
  have h₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  exact (le_mul_of_one_le_left hq h₁).trans (le_add_of_nonneg_left (poissonP_pos ha _).le)

/-- Scalar from the comparison with the unit exponent. -/
def comparison (m : ℕ) (C γ : ℝ) : ℝ :=
  exp (threshold (m + 1) γ) * (costFactor (m + 1) γ * C ^ γ)

theorem comparison_pos (m : ℕ) {C : ℝ} (hC : 0 < C) (γ : ℝ) : 0 < comparison m C γ :=
  mul_pos (exp_pos _) (mul_pos (costFactor_pos _ _) (rpow_pos_of_pos hC γ))

theorem comparison_continuous (m : ℕ) {C : ℝ} (hC : 0 < C) (hγ : 0 ≤ γ) :
    ContinuousAt (comparison m C) γ := by
  have hs : ContinuousAt (costFactor (m + 1)) γ := by
    unfold costFactor
    exact ((continuousAt_id.mul continuousAt_const).sub
      (dysonCost_continuousAt (m + 1) hγ)).rexp
  exact (threshold_continuousAt (m + 1) hγ).rexp.mul
    (hs.mul (continuousAt_const.rpow continuousAt_id (Or.inl hC.ne')))

theorem freeze (hν : ν.real univ = 2 * π) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℂ}, ‖a‖ < 1 → ∀ {γ h : ℝ}, 0 ≤ h → h ≤ γ →
      ∀ z, reference ν m a γ z ≤ comparison m C γ *
        ∑ i, assigned h (pool m a (-a)) i a (-a) z := by
  obtain ⟨C, hC, h⟩ := unit_cap hν m
  refine ⟨C, hC, ?_⟩
  intro a ha γ r hr hg z
  have hb := opposite ha
  have hp (u) := (pool_pos m ha hb u).le
  obtain ⟨i, hi⟩ := h a (-a) ha hb z
  have hQ := (independent_pos i ha hb z).le
  have he := (comparison_pos m hC γ).le
  calc
    _ ≤ exp (threshold (m + 1) γ) * (costFactor (m + 1) γ *
        (C * independent i a (-a) z) ^ γ * ∏ j, pool m a (-a) (z j) ^ (1 - γ)) := by
      rw [reference, weight_power]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => rpow_nonneg (hp _) _)
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow (weight_nonneg _ _ _ (fun _ => zero_le_one) _) hi (hr.trans hg))
        (costFactor_pos _ _).le
    _ = comparison m C γ * assigned γ (pool m a (-a)) i a (-a) z := by
      rw [assigned_eq γ _ i ha hb, mul_rpow hC.le hQ, comparison]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((assigned_order hm ha hg i z).trans
      (Finset.single_le_sum (fun j _ => assigned_nonneg r hp j ha hb z) (Finset.mem_univ i))) he

end Thermal.Stability.Rate.Leading.Cap
