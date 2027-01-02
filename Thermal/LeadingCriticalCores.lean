/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSupply
public import Thermal.RateWidth

@[expose] public section

/-!
# Keep the projection bound independent of the excess

The gain coefficient pays the whole cap cost first. The unnormalised
mass then dominates the original limiting mass. After division, both
selected coordinate measures have kernel coefficient at most one.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {a : ℂ} {γ Z k x : ℝ}
  {W : (Fin (m + 1) → Circle) → ℝ} {ρ : Circle → ℝ}

private theorem core_projection (hν : ν.real univ = 2 * π) (hm : 0 < m) (ha : ‖a‖ < 1)
    (hγ : 0 ≤ γ) (hM : Measurable W) (h : coreSum m ha γ ≤ᵐ[Measure.pi (fun _ => ν)] W)
    (d : CircleData ν (fun y => Z⁻¹ * W y) ρ) (hz : exp (-threshold (m + 1) γ) ≤ Z) :
    retains ν ρ a (-a) ((∫ y, coreSum m ha γ y ∂Measure.pi (fun _ => ν)) / Z) 1 := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  let j : Fin m := ⟨0, hm⟩
  let t (i : Fin (m + 1)) := i.succAbove j
  let r (_ : Fin (m + 1)) := branchCoeff m γ / (2 * π)
  have hr (i) : 0 ≤ r i := div_nonneg (branchCoeff_pos m γ).le two_pi_pos.le
  have hl : ∑ i, r i ≤ Z * 1 := by
    unfold r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      branchCoeff_total, mul_one]
    exact (div_le_self (exp_pos _).le (by linarith [pi_gt_three] : 1 ≤ 2 * π)).trans hz
  have hq (i : Fin (m + 1)) := joint_projections hν i j ha hb hγ (branchCoeff_pos m γ).le
    (ae_of_all _ (coreBranch_le i ha γ))
  have hp (i) := coreBranch_nonneg (m := m) i ha γ
  have hi (i) := coreBranch_integrable (m := m) (ν := ν) i ha hγ
  have hZ := (exp_pos _).trans_le hz
  refine scaled_pieces hM hZ d (Nat.succ_pos m) ha hb zero_le_one
    (selected_pair (s := id) (t := t) (fun i => (i.succAbove_ne j).symm)
      (fun i => coreBranch_measurable i ha hγ) hp h)
    (selected_kernel id ha hr (fun i => (hq i).1) hl)
    (selected_kernel t hb hr (fun i => (hq i).2) hl) ?_ ?_
  · rw [selected_mass id hp hi, mul_div_cancel₀ _ hZ.ne', coreSum_integral m ha hγ]
  · rw [selected_mass t hp hi, mul_div_cancel₀ _ hZ.ne', coreSum_integral m ha hγ]

/-- Pay for lost cap mass using width ≤ scale. The normalized law then
retains its two selected pieces with coefficient one on both sides. -/
private theorem core_gain {A : ℝ} (m : ℕ) (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hA : exp (-threshold (m + 1) γ) * (1 - capCost m * width x) ≤ A)
    (he : Z = A + exp (-threshold (m + 1) γ) * ((capCost m + k) * scale γ x)) :
    exp (-threshold (m + 1) γ) ≤ Z ∧
      Z - A ≤ Z * ((capCost m + k) * scale γ x) ∧
      1 + k * scale γ x ≤ exp (threshold (m + 1) γ) * Z := by
  have hs := (scale_positive γ hx).le
  have hp := (exp_pos (-threshold (m + 1) γ)).le
  have hc : 0 ≤ capCost m := zero_le_two.trans (capCost_two m)
  have h : exp (-threshold (m + 1) γ) * (1 + k * scale γ x) ≤ Z := by
    have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (width_scale γ hx) hc) hp
    linarith only [hA, he, hl]
  have hz := (le_mul_of_one_le_right hp (le_add_of_nonneg_right (mul_nonneg hk hs))).trans h
  refine ⟨hz, ?_, ?_⟩
  · simpa only [he, add_sub_cancel_left] using
      mul_le_mul_of_nonneg_right hz (mul_nonneg (add_nonneg hc hk) hs)
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at h
  exact h

private theorem selected_gain (hν : ν.real univ = 2 * π) (ha : ‖a‖ < 1) (hγ : 0 ≤ γ)
    (hg : γ ≤ 1) (d : CircleData ν (fun y => Z⁻¹ * W y) ρ) (hZ : 0 < Z)
    (hw : W ≤ᵐ[Measure.pi (fun _ => ν)] weight ν γ (pool m a (-a)) (pool m a (-a))) :
    exp (threshold (m + 1) γ) * Z ≤
      exp (threshold (m + 1) γ - deficit ν γ (fun y => Z⁻¹ * W y) ρ) := by
  have hb : ‖-a‖ < 1 := by rwa [norm_neg]
  have hp := pool_continuous m ha hb
  have hs := pool_pos m ha hb
  have p := profile_continuous ν hp fun z => (hs z).le
  have r := reference_continuous hp hs (d.density_integrable (Nat.succ_pos m))
  have he : (∫ z, ρ z ∂ν) = ∫ z, pool m a (-a) z ∂ν := by
    rw [d.mass_eq, pool_mass hν m ha hb, Nat.cast_add, Nat.cast_one]
  have hl : ∀ᵐ y ∂Measure.pi (fun _ => ν),
      Z * (Z⁻¹ * W y) ≤ weight ν γ (pool m a (-a)) (pool m a (-a)) y := by
    filter_upwards [hw] with y hy
    rwa [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
  have h := subdensity_test (Nat.succ_pos m) hγ hg d p r p.mass he hZ hl
  conv_lhs => rw [← exp_log hZ, ← exp_add]
  rw [exp_le_exp]
  linarith only [h]

/-- An excess of the prescribed size supplies a law with fixed projection
bound and a separately controlled fraction outside its two retained cores. -/
theorem selected_trial (hν : ν.real univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ ≤ 1)
    (hk : 0 ≤ k) (hx : 0 ≤ x) (he : aboveCore ν m γ (poleAt_internal hx)
      (exp (-threshold (m + 1) γ) * ((capCost m + k) * scale γ x))) :
    ∃ (P : (Fin (m + 1) → Circle) → ℝ) (w : Circle → ℝ) (r : ℝ),
      CircleData ν P w ∧ 0 ≤ r ∧ r ≤ 1 ∧ 1 - r ≤ (capCost m + k) * scale γ x ∧
      retains ν w (poleAt x) (-poleAt x) r 1 ∧
      1 + k * scale γ x ≤ exp (threshold (m + 1) γ - deficit ν γ P w) := by
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  have hc : 0 ≤ capCost m := zero_le_two.trans (capCost_two m)
  have hu := mul_nonneg (exp_pos (-threshold (m + 1) γ)).le
    (mul_nonneg (add_nonneg hc hk) (scale_positive γ hx).le)
  obtain ⟨U, hM, hp, _, h, hw, hz⟩ := select_above_core hν m ha hγ.le hg hu he
  have hl := (coreSum_mass hν m ha hγ.le).1
  rw [poleAt_re] at hl
  obtain ⟨hd, hr, gain⟩ := core_gain m hk hx hl hz
  have hZ := (exp_pos _).trans_le hd
  have hA := integral_nonneg (μ := Measure.pi fun _ => ν)
    (f := coreSum m ha γ) (coreSum_nonneg m ha γ)
  obtain ⟨h₀, h₁, hr'⟩ := retained_fraction hZ hA ((le_add_of_nonneg_right hu).trans_eq hz.symm) hr
  obtain ⟨w, d⟩ := weight_data hν (Nat.succ_pos m) hγ hg (pool_continuous m ha hb)
    (fun z => (pool_pos m ha hb z).le) hM hp hw rfl hZ
  exact ⟨_, w, _, d, h₀, h₁, hr', core_projection hν hm ha hγ.le hM h d hd,
    gain.trans (selected_gain hν ha hγ.le hg d hZ hw)⟩

end Thermal.Stability.Rate.Leading
