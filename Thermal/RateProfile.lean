/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateQuotient

@[expose] public section

/-!
# The factors comparing a joint branch with the Gibbs weight

All product and logarithm identities use a fixed label. The factors
involving s are kept separate from those involving only the poles.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {m : ℕ} {a b : ℂ} {s : Circle → ℝ} {x : Fin (m + 1) → Circle}

/-- Cost remaining on one branch before summing over the label. -/
def branchCoeff (m : ℕ) (γ : ℝ) : ℝ :=
  exp (-threshold (m + 1) γ) / ((m + 1 : ℕ) : ℝ)

theorem branchCoeff_pos (m : ℕ) (γ : ℝ) : 0 < branchCoeff m γ := by
  unfold branchCoeff
  positivity

theorem branchCoeff_log (m : ℕ) (γ : ℝ) :
    log (branchCoeff m γ) = -threshold (m + 1) γ - log ((m + 1 : ℕ) : ℝ) := by
  rw [branchCoeff, log_div (exp_pos _).ne' (by positivity), log_exp]

/-- Interaction across the split. -/
def crossProduct (i : Fin (m + 1)) (a b : ℂ) (γ : ℝ) (x : Fin (m + 1) → Circle) : ℝ :=
  ∏ j, crossFactor a b (x i) (others i x j) ^ (2 * γ)

theorem crossProduct_pos (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (m + 1)) (γ : ℝ)
    (hx : Function.Injective x) : 0 < crossProduct i a b γ x :=
  Finset.prod_pos fun j _ => rpow_pos_of_pos (crossFactor_pos ha hb (first_ne_other i hx j)) _

theorem crossProduct_log (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (m + 1)) (γ : ℝ)
    (hx : Function.Injective x) :
    log (crossProduct i a b γ x) = 2 * γ * ∑ j, log (crossFactor a b (x i) (others i x j)) := by
  have h (j : Fin m) := crossFactor_pos ha hb (first_ne_other i hx j)
  rw [crossProduct, log_prod (fun j _ => (rpow_pos_of_pos (h j) _).ne'), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => log_rpow (h j) _

/-- Group contribution from the reference profile. -/
def groupRatio (m : ℕ) (b : ℂ) (γ : ℝ) (s : Circle → ℝ) (y : Fin m → Circle) : ℝ :=
  ∏ j, (s (y j) / (m * poissonP b (y j))) ^ (1 - γ)

theorem groupRatio_pos (hb : ‖b‖ < 1) (γ : ℝ) {y : Fin m → Circle}
    (hs : ∀ j, 0 < s (y j)) : 0 < groupRatio m b γ s y := by
  apply Finset.prod_pos
  intro j _
  exact rpow_pos_of_pos (div_pos (hs j) (mul_pos (Nat.cast_pos.mpr (Fin.pos j))
    (poissonP_pos hb _))) _

theorem groupRatio_log (hb : ‖b‖ < 1) (γ : ℝ) {y : Fin m → Circle}
    (hs : ∀ j, 0 < s (y j)) :
    log (groupRatio m b γ s y) = (1 - γ) * ((∑ j, log (s (y j))) -
      (m * log m + (-(m : ℝ) * log (2 * π) + ∑ j, log (K b (y j))))) := by
  have hm (j : Fin m) : 0 < (m : ℝ) := Nat.cast_pos.mpr (Fin.pos j)
  have hp (j : Fin m) := mul_pos (hm j) (poissonP_pos hb (y j))
  have h (j : Fin m) := div_pos (hs j) (hp j)
  have hc (j : Fin m) := log_mul (hm j).ne' (poissonP_pos hb (y j)).ne'
  rw [groupRatio, log_prod (fun j _ => (rpow_pos_of_pos (h j) _).ne')]
  simp only [log_rpow (h _), log_div (hs _).ne' (hp _).ne', hc,
    log_poissonP hb, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem profile_ratio_log (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (γ : ℝ) (hs : ∀ k, 0 < s (x k)) :
    log ((s (x i) / poissonP a (x i)) ^ (1 - γ)) +
      log (groupRatio m b γ s (others i x)) =
      (1 - γ) * ((∑ k, log (s (x k))) + ((m : ℝ) + 1) * log (2 * π) - m * log m -
        log (K a (x i)) - ∑ j, log (K b (others i x j))) := by
  have h (j : Fin m) : 0 < s (others i x j) := hs (i.succAbove j)
  rw [log_rpow (div_pos (hs i) (poissonP_pos ha (x i))), log_div (hs i).ne' (poissonP_pos ha (x i)).ne',
    log_poissonP ha, groupRatio_log hb γ h, Fin.sum_univ_succAbove _ i]
  unfold others
  ring

variable {ν : Measure Circle} [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

include hν

/-- Logarithmic form of the comparison after removing the self energies.
This is the specialization of the weight calculation from RateBudget. -/
theorem log_weight_pool (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (m + 1))
    (γ : ℝ) (hx : Function.Injective x) (hs : ∀ k, 0 < s (x k)) :
    0 < weight ν γ (pool m a b) s x ∧
      log (weight ν γ (pool m a b) s x) = -dysonCost (m + 1) γ +
        γ * (-2 * pairSum (others i x) + log (K a (x i)) +
          m * (∑ j, log (K b (others i x j))) +
          2 * ∑ j, log (crossFactor a b (x i) (others i x j))) +
        (1 - γ) * ∑ k, log (s (x k)) := by
  have hd := chordProduct_pos hx
  have hp (k) := rpow_pos_of_pos (hs k) (1 - γ)
  have hi (k) := mul_pos (exp_pos (2 * γ * circlePotential ν (pool m a b) (x k))) (hp k)
  have hc := rpow_pos_of_pos hd (2 * γ)
  have hπ := Finset.prod_pos (s := Finset.univ) fun k _ => hi k
  unfold weight
  refine ⟨mul_pos (mul_pos (exp_pos _) hc) hπ, ?_⟩
  rw [log_mul (mul_pos (exp_pos _) hc).ne' hπ.ne', log_mul (exp_pos _).ne' hc.ne',
    log_exp, log_rpow hd, log_prod (fun k _ => (hi k).ne'), ← pool_cancel hν ha hb i hx,
    pairSum_eq hx]
  simp_rw [log_mul (exp_pos _).ne' (hp _).ne', log_exp, log_rpow (hs _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Exact density ratio on an injective configuration. -/
theorem weight_factor (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin (m + 1))
    {γ : ℝ} (hγ : 0 ≤ γ) (hx : Function.Injective x) (hs : ∀ k, 0 < s (x k)) :
    weight ν γ (pool m a b) s x =
      branchCoeff m γ * joint i a hb γ x * crossProduct i a b γ x *
        ((s (x i) / poissonP a (x i)) ^ (1 - γ) * groupRatio m b γ s (others i x)) := by
  obtain ⟨hw, he⟩ := log_weight_pool hν ha hb i γ hx hs
  have hd := others_injective i hx
  have hq := joint_pos i ha hb γ hd
  have hc := branchCoeff_pos m γ
  have hu := crossProduct_pos ha hb i γ hx
  have hp := rpow_pos_of_pos (div_pos (hs i) (poissonP_pos ha (x i))) (1 - γ)
  have hg := groupRatio_pos hb γ (y := others i x) (s := s) (fun j => hs (i.succAbove j))
  have h₁ := mul_pos hc hq
  have h₂ := mul_pos h₁ hu
  have h₃ := mul_pos hp hg
  apply log_injOn_pos (by exact hw) (by exact mul_pos h₂ h₃)
  rw [log_mul h₂.ne' h₃.ne', log_mul hp.ne' hg.ne', profile_ratio_log i ha hb γ hs,
    log_mul h₁.ne' hu.ne', log_mul hc.ne' hq.ne', branchCoeff_log, log_joint i ha hb γ hd,
    crossProduct_log ha hb i γ hx, he]
  linear_combination -branch_constant m hγ

end Thermal.Stability.Rate
