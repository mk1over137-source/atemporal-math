/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGroupMass

@[expose] public section

/-!
# The separated singleton window

One label is in a thin annulus around the negative pole. The others
are closer still. Every point misses the positive cap.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {m : ℕ} {d D : ℝ} {z y : Circle}

/-- A closed chord window based at minus one. -/
def window (D : ℝ) : Set Circle := {z | 4 * D ≤ dist z (-1) ∧ dist z (-1) ≤ 1 / 4}

theorem window_measurable (D : ℝ) : MeasurableSet (window D) := by
  rw [window, ofPred_and]
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    (measurableSet_le (by fun_prop) measurable_const)

theorem window_excludes {x : Fin (m + 1) → Circle} (i : Fin (m + 1))
    (hx : x i ∈ window D) (hy : others i x ∈ groupBall m D) :
    ∀ k, x ∉ capEvent k := by
  intro k hk
  have hk' : dist (x k) (-1) ≤ 1 / 4 := by
    by_cases he : k = i
    · subst k
      exact hx.2
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq he
    exact le_trans (hy j) (by linarith [hx.1, hx.2])
  have h := dist_triangle_left (1 : Circle) (-1) (x k)
  rw [opposite_distance] at h
  linarith [hk.1]

theorem window_dist (hz : 4 * D ≤ dist z (-1)) (hy : dist y (-1) ≤ D) :
    3 / 4 * dist z (-1) ≤ dist z y := by
  linarith [dist_triangle z y (-1), hz]

theorem south_denom_upper (hd : 0 ≤ d) (h : d ≤ D) (hz : 4 * D ≤ dist z (-1)) :
    ‖1 - south d * (z : ℂ)‖ ≤ 5 / 4 * dist z (-1) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) dist_nonneg)
  rw [south_denom]
  have hs := pow_le_pow_left₀ hd (show d ≤ dist z (-1) / 4 by linarith) 2
  linarith only [hs, mul_nonneg hd (sq_nonneg (dist z (-1))), sq_nonneg (dist z (-1))]

theorem window_ratio (hd : 0 < d) (h : d ≤ D) (hz : z ∈ window D) (hy : dist y (-1) ≤ D) :
    1 / 4 ≤ crossFactor (-south d) (south d) z y := by
  have hb := south_interior hd (by linarith [hz.1, hz.2])
  have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
  have hn := pole_opposite (-south d)
  rw [neg_neg] at hn
  rw [crossFactor, le_div_iff₀ (mul_pos (pole_denom hb z) (pole_denom ha y)), hn]
  have h₂ : ‖1 - -south d * (y : ℂ)‖ ≤ 2 :=
    (pole_denom_upper _ y).trans (by linarith)
  have he := mul_le_mul (south_denom_upper hd.le h hz.1) h₂ (norm_nonneg _)
    (mul_nonneg (by norm_num) dist_nonneg)
  have hp : 0 ≤ dist z (-1) := dist_nonneg
  linarith only [he, window_dist hz.1 hy, hp,
    mul_nonneg (sq_nonneg ‖-south d‖) (show 0 ≤ dist z y from dist_nonneg)]

/-- Uniform lower coefficient for all powered cross factors. -/
def crossFloor (m : ℕ) (γ : ℝ) : ℝ := ((1 / 4 : ℝ) ^ (2 * γ)) ^ m

theorem crossFloor_pos (m : ℕ) (γ : ℝ) : 0 < crossFloor m γ := by
  unfold crossFloor
  positivity

theorem window_product {γ : ℝ} (hγ : 0 ≤ γ) (hd : 0 < d) (h : d ≤ D)
    {x : Fin (m + 1) → Circle} (i : Fin (m + 1))
    (hx : x i ∈ window D) (hy : others i x ∈ groupBall m D) :
    crossFloor m γ ≤ crossProduct i (-south d) (south d) γ x := by
  have hf : (∏ _j : Fin m, (1 / 4 : ℝ) ^ (2 * γ)) = crossFloor m γ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, crossFloor]
  rw [← hf]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
    rpow_le_rpow (by norm_num) (window_ratio hd h hx (hy j)) (by positivity)

end Thermal.Stability.Rate
