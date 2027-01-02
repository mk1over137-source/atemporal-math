/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularDefs

@[expose] public section

/-!
# Permutation invariance of the pair weights
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

/-- Reindex identical product measures by a permutation. -/
theorem integral_perm (ν : Measure Circle) [IsFiniteMeasure ν] (σ : Equiv.Perm (Fin n))
    (f : (Fin n → Circle) → ℂ) :
    (∫ x, f (x ∘ σ) ∂Measure.pi (fun _ => ν)) = ∫ x, f x ∂Measure.pi (fun _ => ν) := by
  rw [← (measurePreserving_piCongrLeft (fun _ => ν) σ.symm).integral_comp' f]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg f ?_)
  funext i
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => Circle) σ.symm x (σ i)).symm

private theorem pair_square (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∏ i, ∏ j ∈ Finset.Ioi i, f i j) * (∏ i, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ i, ∏ j, if i = j then 1 else f i j := by
  let g := fun i j => if i < j then f i j else 1
  have eq : (∏ i, ∏ j ∈ Finset.Ioi i, f i j) = ∏ i, ∏ j, g i j := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext; simp, Finset.prod_filter]
  rw [eq]
  conv_lhs => rhs; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [g, h, h.not_gt, h.ne]
  · simp [g, h]
  · simp [g, h, h.not_gt, h.ne', hf j i]

private theorem pair_perm (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i)
    (hn : ∀ i j, 0 ≤ f i j) (σ : Equiv.Perm (Fin n)) :
    (∏ i, ∏ j ∈ Finset.Ioi i, f (σ i) (σ j)) = ∏ i, ∏ j ∈ Finset.Ioi i, f i j := by
  apply (mul_self_inj_of_nonneg (Finset.prod_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => hn _ _) (Finset.prod_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => hn _ _)).mp
  rw [pair_square (fun i j => f (σ i) (σ j)) (fun _ _ => hf _ _), pair_square f hf]
  refine Fintype.prod_equiv σ _ _ fun i => Fintype.prod_equiv σ _ _ fun j => ?_
  simp

theorem chordProduct_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → Circle) :
    chordProduct (x ∘ σ) = chordProduct x :=
  pair_perm (fun i j => dist (x i) (x j)) (fun _ _ => dist_comm _ _)
    (fun _ _ => dist_nonneg) σ

theorem smoothWeight_perm (γ : ℝ) {ε : ℝ} (he : 0 ≤ ε) (σ : Equiv.Perm (Fin n))
    (x : Fin n → Circle) : smoothWeight γ ε (x ∘ σ) = smoothWeight γ ε x :=
  pair_perm (fun i j => (dist (x i) (x j) ^ 2 + ε) ^ γ)
    (fun i j => by rw [dist_comm]) (fun _ _ => Real.rpow_nonneg (by positivity) _) σ

end Thermal.Angle
