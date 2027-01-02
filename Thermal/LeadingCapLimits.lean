/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapChange

@[expose] public section

/-!
# Limits at a moving boundary pole

The original variable approaches the opposite pole except at one point
of the integration circle. The surviving chord then refers to the
coordinate in the fixed frame.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

variable {a : ℕ → ℂ} {p y : Circle} {x : ℕ → ℝ}

theorem pole_tendsto (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => poleAt (x k)) atTop (𝓝 (1 : ℂ)) := by
  simpa [poleAt, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((width_zero.comp hx).const_sub 1)

theorem distance_opposite (p : Circle) : dist (-p) p = 2 := by
  change dist ((-p : Circle) : ℂ) (p : ℂ) = _
  rw [Complex.dist_eq, Circle.coe_neg, neg_sub_left, ← two_mul, norm_neg, norm_mul,
    Circle.norm_coe, mul_one, Complex.norm_ofNat]

theorem den_pole (p z : Circle) : den (conj (p : ℂ)) z = dist z p := by
  rw [den, ← norm_numerator, starRingEnd_self_apply]
  exact (Complex.dist_eq (z : ℂ) (p : ℂ)).symm

theorem den_tendsto (ha : Tendsto a atTop (𝓝 (conj (p : ℂ)))) {z : ℕ → Circle}
    (hz : Tendsto z atTop (𝓝 y)) :
    Tendsto (fun k => den (a k) (z k)) atTop (𝓝 (dist y p)) := by
  rw [← den_pole]
  exact ((ha.mul (tendsto_subtype_rng.mp hz)).const_sub 1).norm

private theorem pole_identity (hy : y ≠ p) :
    phi (conj (p : ℂ)) y = ((-p : Circle) : ℂ) := by
  have hne : 1 - conj (p : ℂ) * (y : ℂ) ≠ 0 :=
    norm_pos_iff.mp (show 0 < den (conj (p : ℂ)) y by rw [den_pole]; exact dist_pos.mpr hy)
  have hc : (p : ℂ) * conj (p : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  rw [phi, starRingEnd_self_apply, Circle.coe_neg, div_eq_iff hne,
    mul_sub, mul_one, ← mul_assoc, neg_mul, hc]
  ring

theorem move_tendsto (ha : Tendsto a atTop (𝓝 (conj (p : ℂ))))
    (hi : ∀ᶠ k in atTop, ‖a k‖ < 1) (hy : y ≠ p) :
    Tendsto (fun k => move (a k) y) atTop (𝓝 (-p)) := by
  have hne : 1 - conj (p : ℂ) * (y : ℂ) ≠ 0 :=
    norm_pos_iff.mp (show 0 < den (conj (p : ℂ)) y by rw [den_pole]; exact dist_pos.mpr hy)
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun k => (move (a k) y : ℂ)) atTop (𝓝 ((-p : Circle) : ℂ))
  rw [← pole_identity hy]
  refine ((ha.conj.const_sub (y : ℂ)).div ((ha.mul_const (y : ℂ)).const_sub 1) hne).congr' ?_
  filter_upwards [hi] with k hk
  rw [move_eq hk]
  rfl

theorem adjust_tendsto (ha : Tendsto a atTop (𝓝 (conj (p : ℂ)))) :
    Tendsto (fun k => adjust (a k)) atTop (𝓝 1) := by
  have h : Tendsto (fun k => ‖a k‖) atTop (𝓝 1) := by
    simpa only [Complex.norm_conj, Circle.norm_coe] using ha.norm
  simpa [adjust, Pi.div_def] using (h.const_add 1).div ((h.pow 2).const_add 1) (by norm_num)

theorem stretch_tendsto (ha : Tendsto a atTop (𝓝 (conj (p : ℂ))))
    (hi : ∀ᶠ k in atTop, ‖a k‖ < 1) (hy : y ≠ p) :
    Tendsto (fun k => stretch (a k) y) atTop (𝓝 (dist y p)⁻¹) := by
  have hd := den_tendsto ha (move_tendsto ha hi hy)
  rw [distance_opposite] at hd
  have h : Tendsto (fun k => ‖a k‖) atTop (𝓝 1) := by
    simpa only [Complex.norm_conj, Circle.norm_coe] using ha.norm
  have ht := ((h.pow 2).const_add 1).div
    ((den_tendsto ha (tendsto_const_nhds (x := y))).mul hd)
    (mul_pos (dist_pos.mpr hy) two_pos).ne'
  rw [show (1 + (1 : ℝ) ^ 2) / (dist y p * 2) = (dist y p)⁻¹ by ring] at ht
  exact ht

end Thermal.Stability.Rate.Leading.Cap
