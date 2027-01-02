/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnMain

@[expose] public section

/-!
# The inverse Jacobian on configuration space
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {u : ℂ} {n : ℕ}

theorem inverse_jac (hu : ‖u‖ < 1) (x : Fin n → Circle) :
    jac u x * jac (-u) (shifts hu x) = 1 := by
  unfold jac
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  have hz : ‖(0 : ℂ)‖ < 1 := by simp
  have hp : pole u 0 = -u := by simp [pole]
  have he : K 0 (x i) = 1 := by simp [K]
  change K u (x i) * K (-u) (shift hu (x i)) = 1
  rw [← hp, kernel_shift hu hz, he]

theorem inverse_joint (hu : ‖u‖ < 1) (P : (Fin n → Circle) → ℝ) :
    movedJoint (a := -u) (by rwa [norm_neg]) (movedJoint hu P) = P := by
  have hv : ‖-u‖ < 1 := by rwa [norm_neg]
  funext x
  have h := pull_joint hv (movedJoint hu P) (shifts hu x)
  rw [shifts_left hu x] at h
  have he := congrArg (fun t : ℝ => jac u x * t) h
  rwa [← mul_assoc, inverse_jac, one_mul, pull_joint] at he
end Thermal.Stability.Rate
