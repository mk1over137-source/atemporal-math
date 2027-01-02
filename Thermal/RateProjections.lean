/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateJoint

@[expose] public section

/-!
# Coordinate bounds from the unrestricted product law

The estimates use the exact coefficient of each branch, before dividing
by the integral of the full trial weight.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {m n : ℕ} {γ α : ℝ} {a b : ℂ} {ν : Measure Circle}
  {P U : (Fin n → Circle) → ℝ}

/-- Dominate the joint law first, then take a coordinate. -/
theorem coord_kernel (i : Fin n) (hp : Measurable P) (hα : 0 ≤ α) (ha : ‖a‖ < 1)
    (h : U ≤ᵐ[Measure.pi (fun _ => ν)] fun x => α * P x)
    (he : coord ν P i = law ν (poissonP a)) :
    coord ν U i ≤ law ν (fun z => α / (2 * π) * K a z) := by
  refine (coord_mono i h).trans_eq ?_
  have hfun : (fun z => α / (2 * π) * K a z) = fun z => α * poissonP a z :=
    funext fun _ => by rw [poissonP, div_eq_mul_inv, mul_assoc]
  rw [hfun, law_scale ν (poissonP_continuous ha).measurable hα, ← he]
  unfold coord
  rw [law_scale _ hp hα, Measure.map_smul _ (measurable_pi_apply i).aemeasurable]

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)

include hν

theorem joint_intensity (i : Fin (m + 1)) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) :
    intensity ν (joint i a hb γ) = law ν (pool m a b) := by
  change (∑ j, coord ν (joint i a hb γ) j) = _
  rw [Fin.sum_univ_succAbove _ i, joint_first ν hν i ha hb hγ]
  simp_rw [joint_other ν hν i _ ha hb hγ]
  have hS := law_sum ν (p := fun _ : Fin m => poissonP b)
    (fun _ => (poissonP_continuous hb).measurable) (fun _ z => (poissonP_pos hb z).le)
  rw [← hS, ← law_add ν (poissonP_continuous ha).measurable (fun z => (poissonP_pos ha z).le)
    (fun z => Finset.sum_nonneg (fun _ _ => (poissonP_pos hb z).le))]
  congr 1
  funext z
  simp only [pool, poissonP, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_eq_mul_inv]
  ring

theorem joint_projections (i : Fin (m + 1)) (j : Fin m)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    {Q : (Fin (m + 1) → Circle) → ℝ}
    (h : Q ≤ᵐ[Measure.pi (fun _ => ν)] fun x => α * joint i a hb γ x) :
    coord ν Q i ≤ law ν (fun z => α / (2 * π) * K a z) ∧
      coord ν Q (i.succAbove j) ≤ law ν (fun z => α / (2 * π) * K b z) := by
  have hm := (joint_continuous i ha hb hγ).measurable
  exact ⟨coord_kernel i hm hα ha h (joint_first ν hν i ha hb hγ),
    coord_kernel _ hm hα hb h (joint_other ν hν i j ha hb hγ)⟩

/-- A uniform coefficient times the product law suffices on each branch.
The full weight is allowed an additional part. -/
theorem rawTrial_of_joint (hm : 0 < m) (hγ : 0 < γ) (hg : γ ≤ 1)
    (ha : ‖a‖ < 1) {x c C : ℝ} (hd : 1 - ‖a‖ ≤ width x) (hC : 0 ≤ C)
    {W : (Fin (m + 1) → Circle) → ℝ}
    (hM : Measurable W) (hp : ∀ y, 0 ≤ W y)
    (hw : W ≤ᵐ[Measure.pi (fun _ => ν)] weight ν γ (pool m a (-a)) (pool m a (-a)))
    {Z : ℝ} (hz : (∫ y, W y ∂Measure.pi (fun _ => ν)) = Z) (hZ : 0 < Z)
    {V : Fin (m + 1) → (Fin (m + 1) → Circle) → ℝ}
    (hv : ∀ i, Measurable (V i)) (hV : ∀ i y, 0 ≤ V i y)
    (h : ∀ᵐ y ∂Measure.pi (fun _ => ν), ∑ i, V i y ≤ W y)
    (hα : 0 ≤ α) (hl : (m + 1 : ℝ) * (α / (2 * π)) ≤ Z * C)
    (hq : ∀ i, V i ≤ᵐ[Measure.pi (fun _ => ν)]
      fun y => α * joint i a (b := -a) (by rwa [norm_neg]) γ y)
    (he : Z - (∑ i, ∫ y, V i y ∂Measure.pi (fun _ => ν)) ≤ Z * (C * scale γ x))
    (gain : 1 + c * scale γ x - C * loss γ x ≤ exp (threshold (m + 1) γ) * Z) :
    rawTrial ν (m + 1) γ c C x := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  have hmass : (∫ z, pool m a (-a) z ∂ν) = ((m + 1 : ℕ) : ℝ) := by
    simpa using pool_mass hν m ha hb
  let j : Fin m := ⟨0, hm⟩
  have hq' (i : Fin (m + 1)) := joint_projections hν i j ha hb hγ.le hα (hq i)
  apply rawTrial_of_branches hν (Nat.succ_pos m) hγ hg (pool_continuous m ha hb)
    (pool_pos m ha hb) hmass hM hp hw hz hZ ha hd hC (s := id) (t := fun i => i.succAbove j)
    (fun i => (i.succAbove_ne j).symm) hv hV h (r := fun _ => α / (2 * π))
    (fun _ => div_nonneg hα two_pi_pos.le) _ (fun i => (hq' i).1) (fun i => (hq' i).2)
    he gain
  simpa using hl

end Thermal.Stability.Rate
