/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEntropyBounds

@[expose] public section

/-!
# Stability of the invariant logarithmic depth under fitted shifts
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius
open scoped ComplexConjugate

variable {α a b : ℕ → ℂ}

theorem depth_comm (u v : ℂ) : separation u v = separation v u := by
  have hh : ‖1 - u * conj v‖ = ‖1 - v * conj u‖ := by
    rw [← Complex.norm_conj (1 - u * conj v), map_sub, map_one, map_mul,
      starRingEnd_self_apply, mul_comm]
  rw [separation, separation, hh, mul_comm]

private theorem depth_difference {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    log (separation u v) - log (separation 0 v) =
      log (1 - ‖u‖ ^ 2) - log (‖1 - u * conj v‖ ^ 2) := by
  have he : separation 0 v = 1 - ‖v‖ ^ 2 := by simp [separation]
  rw [he, separation, log_div (mul_pos (numerator hu) (numerator hv)).ne'
    (sq_pos_of_pos (pole_dist hu hv)).ne', log_mul (numerator hu).ne' (numerator hv).ne']
  ring

theorem depth_perturb (hα : ∀ j, ‖α j‖ < 1) (ha : ∀ j, ‖a j‖ < 1) (hb : ∀ j, ‖b j‖ < 1)
    (hp : Tendsto (fun j => ‖pole (α j) (a j)‖) atTop (𝓝 0)) :
    Tendsto (fun j => log (separation (a j) (b j)) - log (separation (α j) (b j)))
      atTop (𝓝 0) := by
  have h : Tendsto (fun j => pole (α j) (a j) * conj (pole (α j) (b j))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hp)
    refine Eventually.of_forall fun j => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (pole_inside (hα j) (hb j)).le
  have hl := (hp.pow 2).const_sub 1
  have hr := (h.const_sub 1).norm.pow 2
  simp only [zero_pow (by decide : 2 ≠ (0 : ℕ)), sub_zero] at hl
  simp only [sub_zero, norm_one, one_pow] at hr
  have ht := (hl.log one_ne_zero).sub (hr.log one_ne_zero)
  rw [sub_self] at ht
  refine ht.congr fun j => ?_
  rw [← separation_shift (hα j) (ha j) (hb j), ← separation_shift (hα j) (hα j) (hb j),
    pole_self, depth_difference (pole_inside (hα j) (ha j)) (pole_inside (hα j) (hb j))]

theorem selected_depth {ν : Measure Circle} {m : ℕ} {γ : ℕ → ℝ} {c L : ℝ}
    {w : ℕ → Window m} (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j))
    (ha : Tendsto (fun j => ‖pole (-south (width (w j).x)) (w j).a‖) atTop (𝓝 0))
    (hb : Tendsto (fun j => ‖pole (south (width (w j).x)) (w j).b‖) atTop (𝓝 0)) :
    Tendsto (fun j => (w j).x + log (separation (w j).a (w j).b)) atTop (𝓝 0) := by
  have hp (j) := poleAt_internal (s j).hx
  have hq (j) : ‖-poleAt (w j).x‖ < 1 := by rw [norm_neg]; exact hp j
  simp only [south, neg_neg] at ha
  have hl := depth_perturb hp (fun j => (s j).ha) (fun j => (s j).hb) ha
  have hr := depth_perturb hq (fun j => (s j).hb) hp hb
  have h := ((balanced_log_depth.comp hx).add hr).add hl
  rw [zero_add, zero_add] at h
  refine h.congr fun j => ?_
  dsimp only [Function.comp_apply]
  rw [depth_comm (w j).b, depth_comm (-poleAt _)]
  ring

end Thermal.Stability.Rate.Leading
