/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularData

@[expose] public section

/-!
# Fractional linear identities for successive shifts
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

variable {u v x : ℂ}

theorem pole_den (hu : ‖u‖ < 1) (hx : ‖x‖ < 1) : 1 - x * conj u ≠ 0 :=
  denominator hx (by rw [Complex.norm_conj]; exact hu.le)

theorem pole_plus_den (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : 1 + v * conj u ≠ 0 := by
  simpa using pole_den (u := -u) (by rwa [norm_neg]) hv

theorem pole_inverse (hu : ‖u‖ < 1) (hx : ‖x‖ < 1) :
    pole u (pole (-u) x) = x := by
  have hn : ‖-u‖ < 1 := by rwa [norm_neg]
  have hd := pole_den hn hx
  have he := pole_den hu (pole_inside hn hx)
  rw [pole, div_eq_iff he, pole]
  field_simp
  rw [map_neg]
  ring

theorem pole_comp (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hx : ‖x‖ < 1) :
    pole v (pole u x) =
      (1 + v * conj u) / (1 + u * conj v) * pole (pole (-u) v) x := by
  have hz := pole_den hu hx
  have hd := pole_plus_den hu hv
  have he := pole_plus_den hv hu
  have hw : pole (-u) v = (u + v) / (1 + v * conj u) := by simp [pole, add_comm]
  rw [pole, pole, div_sub' hz, div_mul_eq_mul_div, sub_div' hz,
    div_div_div_cancel_right₀ hz, hw, pole, map_div₀, map_add, map_add, map_one, map_mul,
    starRingEnd_self_apply, mul_comm (conj v) u]
  rw [sub_div' hd, ← mul_div_assoc x, sub_div' he, div_div_div_comm,
    mul_div_cancel₀ _ (div_ne_zero hd he)]
  congr 1 <;> ring
end Thermal.Stability.Rate
