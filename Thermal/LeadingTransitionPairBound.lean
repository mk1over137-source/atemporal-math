/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionSum

@[expose] public section

/-!
# A bounded regular test at the moving transition
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {a : ℂ} {g : ℝ} {I : Set Circle}

private theorem pair_cross (ha : ‖a‖ < 1) (hr : Cap.radial a 1)
    {v z : Circle} (hv : 3 / 4 ≤ dist v (-1)) (hz : 3 / 4 ≤ dist z 1) :
    crossFactor a (-a) v z ≤ 64 := by
  have he : 1 + ‖a‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg a]
  have hl := mul_le_mul (hr.neg.safe hv) (hr.safe hz) (by norm_num)
    (den_pos (opposite ha) v).le
  rw [crossFactor, pole_opposite,
    div_le_iff₀ (mul_pos (pole_denom (opposite ha) v) (pole_denom ha z))]
  have hh := mul_le_mul he (chord_le_two v z) dist_nonneg (by norm_num)
  unfold den at hl
  linarith only [hl, hh]

private theorem point_bound (m : ℕ) (ha : ‖a‖ < 1) (hr : Cap.radial a 1)
    (hg : 0 < g) (hu : g < 1) {y : Fin 2 → Circle} {z : Circle}
    (hy : 3 / 4 ≤ dist (move (-a) (y 0)) (-1)) (hz : 3 / 4 ≤ dist (move a z) 1) :
    regularFactor m a g y z ≤ 2 ^ 2 * (64 ^ 2 * (1 + (m : ℝ)⁻¹ * 64)) := by
  have hc : 0 ≤ (m : ℝ)⁻¹ := by positivity
  exact mul_le_mul (power_upper hg.le hu.le dist_nonneg (by norm_num) (chord_le_two _ _))
    (mul_le_mul (power_upper hg.le hu.le (crossFactor_nonneg _ _ _ _) (by norm_num)
      (pair_cross ha hr hy hz)) (correction_bound ha hr hc hg.le hz)
      (correction_pos ha hc _ _).le (by norm_num))
    (mul_nonneg (rpow_nonneg (crossFactor_nonneg _ _ _ _) _)
      (correction_pos ha hc _ _).le) (by norm_num)

variable {x γ : ℕ → ℝ} {a : ℕ → ℂ} {I : ℕ → Set Circle}

theorem regular_uniform (l : ℕ) (hf : Frame x (fun k => -a k) I (-1))
    (hr : Frame x a (fun k => (I k)ᶜ) 1) (hγ : Tendsto γ atTop (𝓝 (1 / 2))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, ∀ z, ‖regular l (a k) (I k) (γ k) z‖ ≤ B := by
  obtain ⟨K,hK,hb⟩ := sharp_uniform l hγ
  refine ⟨K * (2 ^ 2 * (64 ^ 2 * (1 + ((l + 1 : ℕ) : ℝ)⁻¹ * 64))) ^ l, by positivity, ?_⟩
  filter_upwards [hb, hf.away, hr.away, hr.inside, hr.aligned, interior hγ]
    with k hk hs ht ha hh hg z
  rw [Real.norm_eq_abs, abs_of_nonneg (regular_nonneg ha _ _ z), regular]
  by_cases hz : z ∈ onSides l (a k) (I k)
  · rw [Set.indicator_of_mem hz]
    refine mul_le_mul (hk _) ?_ (Finset.prod_nonneg fun _ _ =>
      regularFactor_nonneg _ ha _ _ _) hK.le
    have hp := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun j _ => regularFactor_nonneg (l + 1) ha (γ k) z.1 (z.2 j)) fun j _ =>
        point_bound (l + 1) ha hh hg.1 hg.2 (hs _ (hz.1 0)) (ht _ (hz.2 j))
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  rw [Set.indicator_of_notMem hz]
  positivity

end Thermal.Stability.Rate.Leading.Transition
