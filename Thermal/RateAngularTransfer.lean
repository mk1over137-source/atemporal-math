/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularEstimate

@[expose] public section

/-!
# A common frame for all central cuts
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {α R : ℝ} {x : Circle} {T : Circle → Circle}

/-- Inner points go to the negative end, exterior points to the positive end. -/
def mapsCaps (x : Circle) (α R : ℝ) (T : Circle → Circle) : Prop :=
  ∀ z : Circle, (dist x z < α ^ 2 * R → dist (T z) (-1) ≤ 2 * α) ∧
    (R ≤ dist x z → dist (T z) 1 ≤ 4 * α)

theorem cap_action (x : Circle) (ha : 0 < α) (hb : α ≤ 1 / 8)
    (hr : 0 < R) (hs : R ≤ 1 / 2) :
    ∃ T, frameAction T ∧ mapsCaps x α R T := by
  let q : Circle := -1 * x⁻¹
  obtain ⟨hp, hd⟩ := cap_depth ha hb hr hs
  have hu : α * R ≤ 1 := by linarith
  refine ⟨_, (frameAction.shifted (south_interior hp hu)).comp (frameAction.rotate q), ?_⟩
  intro z
  have he : dist (q * z) (-1) = dist x z := by
    have hq : q * x = -1 := by simp [q]
    rw [← hq, dist_comm x]
    change dist ((q : ℂ) * (z : ℂ)) ((q : ℂ) * (x : ℂ)) = dist (z : ℂ) (x : ℂ)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
  simpa only [he, Function.comp_apply] using radial_caps ha hr hd (q * z)

theorem mapsCaps.at_cut (h : mapsCaps x α R T) (hb : α ≤ 1 / 8)
    {t : ℝ} (hl : 3 / 4 ≤ t) (hu : t ≤ 5 / 4) (z : Circle) :
    (dist x z < α ^ 2 * R → ¬dist 1 (T z) < t) ∧
    (R ≤ dist x z → dist 1 (T z) < t) := by
  constructor
  · intro hz
    linarith only [opposite_distance, dist_triangle 1 (T z) (-1), (h z).1 hz, hu, hb]
  · intro hz
    rw [dist_comm]
    linarith only [(h z).2 hz, hl, hb]
end Thermal.Stability.Rate
