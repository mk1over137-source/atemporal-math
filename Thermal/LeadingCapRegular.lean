/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapCells

@[expose] public section

/-!
# The regular factors accompanying two labels on the singleton side

After moving the second positive label into the frame of the remaining
group, that label approaches +1. Its interaction with the remaining
labels consequently gives a positive power of the chord.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

/-- Contribution of one of the labels remaining on the heavy side. -/
def regularFactor (m : ℕ) (a : ℂ) (γ : ℝ) (u : Fin 2 → Circle) (z : Circle) : ℝ :=
  dist (move (-a) (move (-a) (u 1))) z ^ (2 * γ) *
    (crossFactor a (-a) (move (-a) (u 0)) (move a z) ^ (2 * γ) *
      correction a (m : ℝ)⁻¹ γ z)

variable {a : ℂ} {m : ℕ} {γ : ℝ}

theorem regularFactor_nonneg (m : ℕ) (ha : ‖a‖ < 1) (γ : ℝ)
    (u : Fin 2 → Circle) (z : Circle) : 0 ≤ regularFactor m a γ u z :=
  mul_nonneg (rpow_nonneg dist_nonneg _) (mul_nonneg
    (rpow_nonneg (crossFactor_nonneg _ _ _ _) _) (correction_pos ha (by positivity) γ _).le)

private theorem cross_bound (ha : ‖a‖ < 1) (hr : radial a 1)
    {v z : Circle} (hv : 3 / 4 ≤ dist v (-1)) (hz : 3 / 4 ≤ dist z 1) :
    crossFactor a (-a) v z ≤ 64 := by
  have he : 1 + ‖a‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg a]
  have hl := mul_le_mul (hr.neg.safe hv) (hr.safe hz) (by norm_num)
    (den_pos (opposite ha) v).le
  rw [crossFactor, pole_opposite,
    div_le_iff₀ (mul_pos (pole_denom (opposite ha) v) (pole_denom ha z))]
  exact (mul_le_mul he (chord_le_two v z) dist_nonneg (by norm_num)).trans
    (by unfold den at hl; linarith only [hl])

theorem regularFactor_bound (m : ℕ) (ha : ‖a‖ < 1) (hr : radial a 1)
    (hγ : 0 < γ) (hg : γ ≤ 1 / 2) {u : Fin 2 → Circle} {z : Circle}
    (hu : 3 / 4 ≤ dist (move (-a) (u 0)) (-1)) (hz : 3 / 4 ≤ dist (move a z) 1) :
    regularFactor m a γ u z ≤ 2 * (64 * (1 + (m : ℝ)⁻¹ * 64)) := by
  have hp {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) (hb : 1 ≤ b) : s ^ (2 * γ) ≤ b := by
    apply (rpow_le_rpow hs hsb (by positivity : 0 ≤ 2 * γ)).trans
    simpa only [Real.rpow_one] using
      rpow_le_rpow_of_exponent_le hb (show 2 * γ ≤ 1 by linarith)
  exact mul_le_mul (hp dist_nonneg (chord_le_two _ _) (by norm_num))
    (mul_le_mul (hp (crossFactor_nonneg _ _ _ _) (cross_bound ha hr hu hz) (by norm_num))
      (correction_bound ha hr (by positivity) hγ.le hz)
      (correction_pos ha (by positivity) _ _).le (by norm_num))
    (mul_nonneg (rpow_nonneg (crossFactor_nonneg _ _ _ _) _)
      (correction_pos ha (by positivity) _ _).le) (by norm_num)

variable {a : ℕ → ℂ} {I : ℕ → Set Circle} {γ : ℕ → ℝ} {g : ℝ}

private theorem twice_light (hs : Side (fun k => -a k) I (-1)) {v : Circle}
    (hv : v ≠ -1) :
    Tendsto (fun k => move (-a k) (move (-a k) v)) atTop (𝓝 1) := by
  have hu := move_tendsto hs.tends hs.inside hv
  rw [neg_neg] at hu
  have hp : Tendsto (fun k => -a k) atTop (𝓝 (-1 : ℂ)) := by
    simpa only [Circle.coe_neg, Circle.coe_one, map_neg, map_one] using hs.tends
  have hz : Tendsto (fun k => (move (-a k) v : ℂ)) atTop (𝓝 1) := by
    simpa only [Circle.coe_one] using tendsto_subtype_rng.mp hu
  have he := (hz.sub hp.conj).div ((hp.mul hz).const_sub 1) (by norm_num)
  rw [map_neg, map_one, neg_mul, one_mul, div_self (by norm_num : (1 : ℂ) - -1 ≠ 0)] at he
  apply tendsto_subtype_rng.mpr
  rw [Circle.coe_one]
  refine he.congr' ?_
  filter_upwards [hs.inside] with k hk
  rw [Pi.div_apply, move_eq hk]
  rfl

private theorem cross_limit (hs : Side (fun k => -a k) I (-1))
    {J : ℕ → Set Circle} (ht : Side a J 1) {u z : Circle} (hu : u ≠ -1) (hz : z ≠ 1) :
    Tendsto (fun k => crossFactor (a k) (-a k) (move (-a k) u) (move (a k) z))
      atTop (𝓝 1) := by
  have h₁ := move_tendsto hs.tends hs.inside hu
  have h₂ := move_tendsto ht.tends ht.inside hz
  have h₃ := den_tendsto hs.tends h₁
  have h₄ := den_tendsto ht.tends h₂
  rw [distance_opposite] at h₃ h₄
  rw [neg_neg] at h₁
  have h₅ := h₁.dist h₂
  rw [dist_comm (1 : Circle), distance_opposite] at h₅
  have hn : Tendsto (fun k => ‖a k‖) atTop (𝓝 1) := by
    simpa only [Complex.norm_conj, Circle.norm_coe] using ht.tends.norm
  have he := ((((hn.pow 2).const_add 1).mul h₅).div (h₃.mul h₄) (by norm_num))
  rw [show (1 + (1 : ℝ) ^ 2) * 2 / (2 * 2) = 1 by norm_num] at he
  simp_rw [crossFactor, pole_opposite]
  exact he

theorem regularFactor_tendsto (m : ℕ) (hs : Side (fun k => -a k) I (-1))
    {J : ℕ → Set Circle} (ht : Side a J 1) (hγ : Tendsto γ atTop (𝓝 g))
    {u : Fin 2 → Circle} {z : Circle} (hu : ∀ i, u i ≠ -1) (hz : z ≠ 1) :
    Tendsto (fun k => regularFactor m (a k) (γ k) u z) atTop (𝓝 (dist z 1 ^ (2 * g))) := by
  have hd := (twice_light hs (hu 1)).dist (tendsto_const_nhds (x := z))
  rw [dist_comm (1 : Circle) z] at hd
  have hu' := (cross_limit hs ht (hu 0) hz).rpow (hγ.const_mul 2) (Or.inl one_ne_zero)
  have hv := correction_tendsto ht.tends ht.inside hz (m : ℝ)⁻¹ hγ
  have h := (hd.rpow (hγ.const_mul 2) (Or.inl (dist_pos.mpr hz).ne')).mul (hu'.mul hv)
  rw [one_rpow, one_mul, mul_one] at h
  exact h

end Thermal.Stability.Rate.Leading.Cap
