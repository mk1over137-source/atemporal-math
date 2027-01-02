/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingDefs

@[expose] public section

/-!
# No common starting cutoff near the transition

A critical trial at a higher entropy cutoff has enough slack to survive a
change of parameter. Its gap beats either nearby exponential scale.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- The angular normalization varies continuously, including at zero. -/
theorem angleCost_continuousAt (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousAt (angleCost n) γ := by
  have hG {x : ℝ} (hx : 0 < x) : ContinuousAt Gamma x :=
    (differentiableAt_Gamma fun m => ne_of_gt
      ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans_lt hx)).continuousAt
  have hnum : ContinuousAt (fun y : ℝ => Gamma (1 + y * n)) γ :=
    (hG (x := 1 + γ * n) (by positivity)).comp
      (f := fun y : ℝ => 1 + y * n) (by fun_prop)
  have hden : ContinuousAt (fun y : ℝ => Gamma (1 + y)) γ :=
    (hG (x := 1 + γ) (by positivity)).comp
      (f := fun y : ℝ => 1 + y) (by fun_prop)
  have hp : 0 < Gamma (1 + γ) ^ n := pow_pos (Gamma_pos_of_pos (by positivity)) n
  have hlin : ContinuousAt (fun y : ℝ => y * n * log (2 * π)) γ := by fun_prop
  apply hlin.add
  exact (hnum.div (hden.pow n) hp.ne').log
    (div_pos (Gamma_pos_of_pos (by positivity)) hp).ne'

/-- The Dyson cost is continuous throughout the nonnegative parameter range. -/
theorem dysonCost_continuousAt (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousAt (dysonCost n) γ := by
  unfold dysonCost
  exact (angleCost_continuousAt n hγ).add (by fun_prop)

/-- Continuity of the splitting threshold, including both endpoints. -/
theorem threshold_continuousAt (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousAt (threshold n) γ :=
  (((dysonCost_continuousAt n hγ).sub (dysonCost_continuousAt 1 hγ)).sub
    (dysonCost_continuousAt (n - 1) hγ)).sub continuousAt_const

/-- For a fixed pair of densities only the scalar coefficients vary. -/
private theorem fixed_law_continuousAt {n : ℕ} (ν : Measure Circle)
    (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousAt (fun y => Stability.joint ν y P) γ ∧
    ContinuousAt (fun y => threshold n y - deficit ν y P ρ) γ := by
  have ha := angleCost_continuousAt n hγ
  have hd := dysonCost_continuousAt n hγ
  constructor
  · unfold Stability.joint
    fun_prop
  apply (threshold_continuousAt n hγ).sub
  unfold deficit
  fun_prop

/-- Off the transition, the scale agrees with a continuous exponential expression. -/
private theorem scale_off_half (γ t : ℝ) (hne : γ ≠ 1 / 2) :
    scale γ t = exp (-(min γ (1 / 2)) * t) := by
  rcases lt_or_ge γ (1 / 2) with h | h
  · rw [scale, ite_eq_left h, min_eq_left h.le]
  rw [scale, ite_eq_right h.not_gt, ite_eq_right hne, width, min_eq_right h]
  congr 1
  ring

/-- Arbitrarily late cutoffs at which a uniform upper bound fails on both sides. -/
theorem no_common_upper (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) (C : ℝ) (hc : 0 < C) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ ∀ᶠ γ : ℝ in 𝓝[≠] (1 / 2),
      γ ∈ Ioo (0 : ℝ) 1 ∧ ∃ g ∈ gaps ν n γ t, C * scale γ t < g := by
  have hh : 0 < (1 / 2 : ℝ) := by norm_num
  obtain ⟨c, S, hpos, hlower⟩ := lower_through_half hν hn hh le_rfl
  obtain ⟨x, hx, hbig⟩ := scale_exp_large (γ := 1 / 2) le_rfl hpos
    (C * exp (1 / 2)) (max S (T + 1))
  obtain ⟨hxS, hxT⟩ := max_le_iff.mp hx
  obtain ⟨g, ⟨P, ρ, ha, hk, _, rfl⟩, hg⟩ := (hlower x hxS).2.2.1
  let t := x - 1
  have hslack : t < Stability.joint ν (1 / 2) P := (sub_lt_self x one_pos).trans_le hk
  have hgap : C * exp (-(min (1 / 2 : ℝ) (1 / 2)) * t) <
      threshold n (1 / 2) - deficit ν (1 / 2) P ρ := by
    apply lt_of_mul_lt_mul_right _ (exp_pos (x / 2)).le
    have hshift : -(1 / 2) * t + x / 2 = 1 / 2 := by
      dsimp [t]
      ring
    rw [mul_assoc, ← exp_add, min_self, hshift]
    exact hbig.trans_le (mul_le_mul_of_nonneg_right hg (exp_pos _).le)
  obtain ⟨hK, hG⟩ := fixed_law_continuousAt ν P ρ hh.le
  have hE : ContinuousAt (fun y : ℝ => C * exp (-(min y (1 / 2)) * t)) (1 / 2) := by
    fun_prop
  have hi : ∀ᶠ γ : ℝ in 𝓝 (1 / 2), γ ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhds hh (by norm_num)
  refine ⟨t, le_sub_iff_add_le.mpr hxT, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hi.filter_mono nhdsWithin_le_nhds,
    (continuousAt_const.eventually_lt hK hslack).filter_mono nhdsWithin_le_nhds,
    (hE.eventually_lt hG hgap).filter_mono nhdsWithin_le_nhds] with γ hne hγ hkt hgt
  refine ⟨hγ, _, ⟨P, ρ, ha, hkt.le, (mul_pos hc (exp_pos _)).trans hgt, rfl⟩, ?_⟩
  rw [scale_off_half γ t (mem_compl_singleton_iff.mp hne)]
  exact hgt

end Thermal.Stability.Rate.Leading
