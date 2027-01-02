/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnergyLimit

@[expose] public section

/-!
# Composing shifts at boundary points
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {u v : ℂ}

/-- The parameter is the point sent to zero, so the argument of shift is its conjugate. -/
def centerShift (hu : ‖u‖ < 1) : Circle → Circle :=
  shift (a := conj u) (by rwa [Complex.norm_conj])

theorem centerShift_coe (hu : ‖u‖ < 1) (z : Circle) :
    (centerShift hu z : ℂ) = pole u z := by
  change phi (conj u) z = _
  rw [phi, pole, starRingEnd_self_apply, mul_comm (conj u)]

theorem centerShift_left (hu : ‖u‖ < 1) :
    Function.LeftInverse (centerShift hu) (centerShift (u := -u) (by rwa [norm_neg])) := by
  have h : ‖conj (-u)‖ < 1 := by rwa [Complex.norm_conj, norm_neg]
  intro z
  apply Circle.ext
  have e := congrArg (fun x : Circle => (x : ℂ)) (shift_left h z)
  change phi (-(conj (-u))) (phi (conj (-u)) z) = (z : ℂ) at e
  rw [map_neg, neg_neg] at e
  change phi (conj u) (phi (conj (-u)) z) = (z : ℂ)
  rwa [map_neg]

theorem centerShift_comp (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (z : Circle) :
    (centerShift hv (centerShift hu z) : ℂ) =
      (1 + v * conj u) / (1 + u * conj v) * pole (pole (-u) v) z := by
  have hz : 1 - (z : ℂ) * conj u ≠ 0 := by
    rw [mul_comm]
    exact denominator (by rwa [Complex.norm_conj]) (Circle.norm_coe z).le
  have hd := pole_plus_den hu hv
  have he := pole_plus_den hv hu
  have hw : pole (-u) v = (u + v) / (1 + v * conj u) := by simp [pole, add_comm]
  rw [centerShift_coe, centerShift_coe, pole, pole, div_sub' hz, div_mul_eq_mul_div,
    sub_div' hz, div_div_div_cancel_right₀ hz, hw, pole, map_div₀, map_add, map_add, map_one,
    map_mul, starRingEnd_self_apply, mul_comm (conj v) u]
  rw [sub_div' hd, ← mul_div_assoc (z : ℂ), sub_div' he, div_div_div_comm,
    mul_div_cancel₀ _ (div_ne_zero hd he)]
  congr 1 <;> ring
end Thermal.Stability.Rate
