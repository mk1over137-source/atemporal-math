/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateShift
public import Thermal.RateKernel

@[expose] public section

/-!
# Two retained marginals under arbitrary centring

Moving the whole law also moves the two subdensities. All order hypotheses
on them are almost everywhere, and the leftover mass can have any shape.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

/-- Lower mass and upper kernel bounds for two pieces of the intensity. -/
def retains (ν : Measure Circle) (ρ : Circle → ℝ) (a b : ℂ) (m C : ℝ) : Prop :=
  ∃ f g : Circle → ℝ, Measurable f ∧ Measurable g ∧ Integrable f ν ∧ Integrable g ν ∧
    (∀ᵐ z ∂ν, 0 ≤ f z ∧ 0 ≤ g z ∧ f z + g z ≤ ρ z) ∧
    (∀ᵐ z ∂ν, f z ≤ C * K a z) ∧ (∀ᵐ z ∂ν, g z ≤ C * K b z) ∧
    m ≤ (∫ z, f z ∂ν) ∧ m ≤ ∫ z, g z ∂ν

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u a b : ℂ}
  {f ρ : Circle → ℝ} {m C : ℝ}

/-- Pulling a conull set back by a disk shift. -/
theorem ae_shift (hu : ‖u‖ < 1) {p : Circle → Prop} (h : ∀ᵐ z ∂ν, p z) :
    ∀ᵐ z ∂ν, p (shift hu z) := by
  rw [← map_kernel ν hu] at h
  have ht := ae_of_ae_map (shift_continuous hu).measurable.aemeasurable h
  rw [ae_withDensity_iff (K_continuous hu).measurable.ennreal_ofReal] at ht
  exact ht.mono fun z hz => hz (ENNReal.ofReal_pos.mpr (K_pos hu z)).ne'

theorem ae_of_shift (hu : ‖u‖ < 1) {p : Circle → Prop} (h : ∀ᵐ z ∂ν, p (shift hu z)) :
    ∀ᵐ z ∂ν, p z := by
  have hv : ‖-u‖ < 1 := by rwa [norm_neg]
  filter_upwards [ae_shift hv h] with z hz
  have he : shift hu (shift hv z) = z := by simpa using shift_left hv z
  exact he ▸ hz

theorem piece_shift (hu : ‖u‖ < 1) (hf : Measurable f) (hi : Integrable f ν) :
    Integrable (movedDensity hu f) ν ∧ (∫ z, movedDensity hu f z ∂ν) = ∫ z, f z ∂ν := by
  have h := point_change ν hu
  have hm := measurable_movedDensity hu hf
  rw [h.integrable hm, h.integral hm]
  simpa only [pull_density hu f] using And.intro hi (rfl : (∫ z, f z ∂ν) = ∫ z, f z ∂ν)

theorem piece_dominated_shift (hu : ‖u‖ < 1) (ha : ‖a‖ < 1)
    (h : ∀ᵐ z ∂ν, f z ≤ C * K a z) :
    ∀ᵐ z ∂ν, movedDensity hu f z ≤ C * K (pole u a) z := by
  apply ae_of_shift hu
  filter_upwards [h] with z hz
  apply le_of_mul_le_mul_left _ (K_pos hu z)
  rw [pull_density, mul_left_comm, kernel_shift hu ha]
  exact hz

theorem retains.shifted (h : retains ν ρ a b m C) (hu : ‖u‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    retains ν (movedDensity hu ρ) (pole u a) (pole u b) m C := by
  obtain ⟨f, g, mf, mg, hf, hg, hsum, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨if', ef⟩ := piece_shift hu mf hf
  obtain ⟨ig', eg⟩ := piece_shift hu mg hg
  refine ⟨_, _, measurable_movedDensity hu mf, measurable_movedDensity hu mg, if', ig', ?_,
    piece_dominated_shift hu ha h₁, piece_dominated_shift hu hb h₂, h₃.trans_eq ef.symm,
    h₄.trans_eq eg.symm⟩
  apply ae_of_shift hu
  filter_upwards [hsum] with z hz
  have hp := K_pos hu z
  refine ⟨le_of_mul_le_mul_left ?_ hp, le_of_mul_le_mul_left ?_ hp,
    le_of_mul_le_mul_left ?_ hp⟩
  · rw [mul_zero, pull_density]
    exact hz.1
  · rw [mul_zero, pull_density]
    exact hz.2.1
  · rw [mul_add, pull_density, pull_density, pull_density]
    exact hz.2.2

/-- The logarithmic depth gained from two initially opposite poles is
independent of the choice of the new frame. -/
theorem antipodal_depth (hu : ‖u‖ < 1) {x : ℝ} (hw : 1 - ‖a‖ ≤ width x)
    (ha : ‖a‖ < 1) :
    x - log 4 ≤ -log ((1 - ‖pole u a‖ ^ 2) * (1 - ‖pole u (-a)‖ ^ 2)) := by
  have hn : ‖-a‖ < 1 := by rwa [norm_neg]
  have hp := mul_pos (numerator (pole_inside hu ha)) (numerator (pole_inside hu hn))
  have he : 1 - ‖a‖ ^ 2 ≤ 2 * width x := by
    nlinarith only [hw, sq_nonneg (1 - ‖a‖)]
  have ht := log_le_log hp ((antipodal_widths hu ha).trans
    (pow_le_pow_left₀ (numerator ha).le he 2))
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  rw [log_pow, width, log_mul two_ne_zero (exp_pos _).ne', log_exp,
    Nat.cast_ofNat] at ht
  linarith only [ht, h4]

/-- Either the balanced construction or the distance parametrization
gives the same depth estimate after every common shift. -/
theorem pair_depth (hu : ‖u‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {x : ℝ}
    (hd : (b = -a ∧ 1 - ‖a‖ ≤ width x) ∨ separation a b ≤ exp (-x)) :
    x - log 4 ≤ -log ((1 - ‖pole u a‖ ^ 2) * (1 - ‖pole u b‖ ^ 2)) := by
  rcases hd with ⟨rfl, hw⟩ | hs
  · exact antipodal_depth hu hw ha
  have ha' := pole_inside hu ha
  have hb' := pole_inside hu hb
  have ht : ‖1 - pole u a * conj (pole u b)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_conj]
    linarith only [ha', mul_le_of_le_one_right (norm_nonneg (pole u a)) hb'.le]
  have he := (separation_shift hu ha hb).trans_le hs
  unfold separation at he
  have hm := denominator ha' (show ‖conj (pole u b)‖ ≤ 1 by simpa using hb'.le)
  rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hm))] at he
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hh := log_le_log (mul_pos (numerator ha') (numerator hb'))
    (he.trans (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le))
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num, log_mul (exp_pos _).ne' (by norm_num), log_exp] at hh
  linarith only [hh]

theorem retains.entropy (h : retains ν ρ a b m C) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (d : Profile ν ρ) :
    m * (-log ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2))) ≤
      (∫ z, ρ z * log (ρ z) ∂ν) + (3 + (C + C) * log 4) * ν.real Set.univ := by
  obtain ⟨f, g, _, _, hf, hg, hsum, h₁, h₂, h₃, h₄⟩ := h
  exact two_kernel_floor ha hb d hf hg hsum h₁ h₂ h₃ h₄

/-- Every moved intensity with two retained pieces satisfies the same
lower bound. The coefficient m can be any common retained mass in [0,1]. -/
theorem retains.moved_entropy (h : retains ν ρ a b m C) (hu : ‖u‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {x : ℝ}
    (hw : (b = -a ∧ 1 - ‖a‖ ≤ width x) ∨ separation a b ≤ exp (-x))
    (hm : 0 ≤ m) (hm' : m ≤ 1)
    (d : Profile ν (movedDensity hu ρ)) :
    m * x ≤ (∫ z, movedDensity hu ρ z * log (movedDensity hu ρ z) ∂ν) +
      (3 + (C + C) * log 4) * ν.real Set.univ + log 4 := by
  have hh := (h.shifted hu ha hb).entropy (pole_inside hu ha) (pole_inside hu hb) d
  have he := mul_le_mul_of_nonneg_left (pair_depth hu ha hb hw) hm
  have hl := mul_le_of_le_one_left (log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)) hm'
  linarith only [hh, he, hl]

end Thermal.Stability.Rate
