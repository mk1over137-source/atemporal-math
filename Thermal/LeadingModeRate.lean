/-
Copyright (c) 2026–2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingSeparation

@[expose] public section

/-!
# Uniform recovery of each fixed mode on an interior interval
-/

open scoped ComplexConjugate
open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/- Adapted from StabLower with the same flow dissipation. Use one
separation constant and bound the remaining prefactors by continuity. -/

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Poisson Angle Set

variable {ν : Measure Circle} {ρ : Circle → ℝ}

private def retained (n k : ℕ) : ℝ :=
  2 * π * (exp (-2))^(k+1) / n * ((k : ℝ) + 1)

private theorem lower [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hn : 0 < n) (hm : ∫ y, ρ y ∂ν = n) (hs : s ∈ Icc (1 : ℝ) 2) (k : ℕ) :
    retained n k * ‖circleModes ν ρ k‖ ≤
    ‖∫ z, (p n (circleModes ν ρ) s z : ℂ) * (z : ℂ)^(k+1) ∂ν‖ := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  rw [smoothed_moment ν hν hi hn hm (one_pos.trans_le hs.1), norm_mul, norm_smul,
    norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg two_pi_pos.le, Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1), Complex.norm_conj, retained, mul_assoc]
  gcongr
  exact hs.2

private theorem first_square [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) (h0 : ∀ x, 0 ≤ ρ x)
    (hn : 0 < n) (hm : ∫ y, ρ y ∂ν = n) (hs : s ∈ Icc (1 : ℝ) 2) (k : ℕ)
    (B : Outer.Factor (p n (circleModes ν ρ) s)) :
    (retained n k)^2 * ‖circleModes ν ρ k‖^2 ≤
      16 * (2 * π) * ∫ z, ‖firstTest B z‖^2 ∂ν := by
  have h := (lower hν hn hm hs k).trans (moment_first ν B k fun z => (p_bounds h0 hn hm hs.1 z).2)
  have h' := pow_le_pow_left₀ (by unfold retained; positivity) h 2
  rw [mul_pow, mul_pow] at h'
  exact h'.trans (by
    rw [mul_assoc (16:ℝ), show (16 : ℝ) = 4^2 by norm_num]
    exact mul_le_mul_of_nonneg_left (average_sq ν hν (first_cont B)) (by norm_num))

private def massBound (ν : Measure Circle) (n : ℕ) (γ : ℝ) : ℝ :=
  1 + exp (tiltBound n γ) * (∫ x : Fin n → Circle, chordProduct x ^ (2 * γ)
    ∂Measure.pi (fun _ => ν))

private theorem massBound_pos (ν : Measure Circle) (n : ℕ) (γ : ℝ) :
    0 < massBound ν n γ := by
  have hw : ∀ x : Fin n → Circle, 0 ≤ chordProduct x ^ (2 * γ) :=
    fun x => rpow_nonneg (chordProduct_nonneg _) _
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (exp_pos _).le (integral_nonneg hw))

private theorem mass_upper [ν.IsHaarMeasure] (hγ : 0 ≤ γ) {f : Boundary n}
    (hf : ∀ x, ‖f x‖^2 ≤ exp (tiltBound n γ)) :
    (Angle.law ν γ f).real univ ≤ massBound ν n γ := by
  let := law_finite ν hγ f
  have hw := Weighted.continuous_weight (n := n) hγ
  have h1 : (Angle.law ν γ f).real univ = ∫ _x, (1:ℝ) ∂Angle.law ν γ f := by simp
  rw [h1, law_integral ν hγ]
  simp only [mul_one]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  rw [← integral_const_mul]
  apply integral_mono
  · exact (hw.mul (f.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul hw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro x
  dsimp only
  rw [mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (hf x) (rpow_nonneg (chordProduct_nonneg _) _)

private theorem law_lower [ν.IsHaarMeasure] (hγ : 0 ≤ γ) {f : Boundary n}
    (hf : ∀ x, exp (-tiltBound n γ) ≤ ‖f x‖^2) (v : Circle → ℂ) (hv : Continuous v) :
    exp (-tiltBound n γ) * (∫ x : Fin n → Circle, chordProduct x ^ (2 * γ) *
      ‖∑ i, v (x i)‖^2 ∂Measure.pi (fun _ => ν)) ≤
      ∫ x, ‖∑ i, v (x i)‖^2 ∂Angle.law ν γ f := by
  have hw := Weighted.continuous_weight (n := n) hγ
  have ht : Continuous (fun x : Fin n → Circle => ‖∑ i, v (x i)‖^2) := by fun_prop
  rw [law_integral ν hγ, ← integral_const_mul]
  apply integral_mono
  · exact (continuous_const.mul (hw.mul ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((hw.mul (f.continuous.norm.pow 2)).mul ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro x
  dsimp only
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf x) (sq_nonneg _))
    (rpow_nonneg (chordProduct_nonneg _) _)

private theorem test_lower [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ < 1)
    (hn : 0 < n) (h0 : ∀ x, 0 ≤ ρ x) (hm : ∫ y, ρ y ∂ν = n)
    (ht : Summable fun k : ℕ => ((k : ℝ)+1) * ‖circleModes ν ρ k‖ ^ 2)
    (hz : circleModes ν ρ 0 = 0) (hs : 1 ≤ s)
    (B : Outer.Factor (p n (circleModes ν ρ) s)) :
    (2 * Angle.recovery n γ * exp (-tiltBound n γ)) *
      (∫ x : Fin n → Circle, chordProduct x ^ (2 * γ) * ‖∑ i, firstTest B (x i)‖^2
        ∂Measure.pi (fun _ => ν)) ≤ massBound ν n γ * instant ν n γ (circleModes ν ρ) s := by
  have hs' := one_pos.trans_le hs
  have hp := p_positive ν h0 hn hm hs'
  obtain ⟨F, H, hG, he, hh⟩ := graph_field γ ht hs' B
  let f := NormedSpace.exp F
  have hf (x) : ‖f x‖ ^ 2 = tilt γ (V (circleModes ν ρ)) (p n (circleModes ν ρ)) s x := by
    rw [show f = _ from rfl, ev_exp, he]
    exact norm_exp_field γ ht hs' B x
  have hμ : (Angle.law ν γ f).IsOpenPosMeasure := full_law ν hγ (f := f) fun x => by
    simp [f, ev_exp, Complex.exp_ne_zero]
  have hr := rate_recovery ν hγ hg.le hn ht hs' hp B hG.exponential hh hf hz
  have hb (x) := tilt_bounds hγ.le hg.le h0 hn hm hs x
  have hl := law_lower (f := f) hγ.le (ν := ν)
    (fun x => (hb x).1.trans_eq (hf x).symm) _ (first_cont B)
  have hu := mass_upper (f := f) hγ.le (ν := ν) (fun x => (hf x).trans_le (hb x).2)
  have hd := poisson_sign ν hγ hg.le hn _ ht s hs' hp
  rw [mul_assoc (2 * Angle.recovery n γ)]
  exact (mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) (recovery_pos hγ hg n).le)).trans
    (hr.trans (mul_le_mul_of_nonneg_right hu hd))


private theorem massBound_cont [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (n : ℕ) (hγ : 0 < γ) : ContinuousAt (massBound ν n) γ := by
  let f (x : ℝ) := exp (-angleCost n x) / ((2 * π) ^ (1 - x)) ^ n
  have h (x) (hx : 0 ≤ x) : massBound ν n x = 1 + exp (tiltBound n x) * (f x)⁻¹ := by
    have he := Sharp.P_mass ν hν n hx
    unfold Sharp.P at he
    rw [integral_const_mul] at he
    have hm := (eq_inv_of_mul_eq_one_right he)
    unfold massBound f
    rw [hm]
  have ht : ContinuousAt f γ := by
    have ha := angleCost_continuousAt n hγ.le
    unfold f
    fun_prop (disch := positivity)
  have hh : ContinuousAt (fun x => 1 + exp (tiltBound n x) * (f x)⁻¹) γ := by
    have hp : 0 < f γ := by unfold f; positivity
    exact continuousAt_const.add ((show ContinuousAt (fun x => exp (tiltBound n x)) γ by
      unfold tiltBound; fun_prop).mul (ht.inv₀ hp.ne'))
  exact hh.congr (by filter_upwards [le_mem_nhds hγ] with x hx; exact (h x hx).symm)

/-- At every time in [1,2], each prescribed Fourier mode of the initial
density is controlled by the dissipation. The constant may grow with k. -/
theorem mode_rate_compact [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1)
    (hn : 0 < n) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc a b, ∀ ρ : Circle → ℝ, (∀ z, 0 ≤ ρ z) → (∫ z, ρ z ∂ν = n) →
      (Summable fun j : ℕ => ((j : ℝ)+1) * ‖circleModes ν ρ j‖ ^ 2) →
      circleModes ν ρ 0 = 0 → ∀ s ∈ Icc (1 : ℝ) 2,
      ‖circleModes ν ρ k‖^2 ≤ C * instant ν n γ (circleModes ν ρ) s := by
  obtain ⟨c, hc, hsep⟩ := separation_uniform ν hn
  have hd : 0 < retained n k := by unfold retained; positivity
  let w (γ : ℝ) := 2 * Angle.recovery n γ * exp (-tiltBound n γ)
  let M (γ : ℝ) := 16 * (2 * π) * massBound ν n γ / (w γ * c * (retained n k)^2)
  have hw (u) (hu : u ∈ Icc a b) : 0 < w u :=
    mul_pos (mul_pos (by norm_num)
      (recovery_pos (ha.trans_le hu.1) (hu.2.trans_lt hb) n)) (exp_pos _)
  have hM : ContinuousOn M (Icc a b) := by
    intro u hu
    have hv : Continuous w := by unfold w Angle.recovery tiltBound; fun_prop
    exact ((continuousAt_const.mul (massBound_cont hν n (ha.trans_le hu.1))).div
      ((hv.continuousAt.mul_const c).mul_const _) (mul_pos (mul_pos (hw u hu) hc)
        (sq_pos_of_pos hd)).ne').continuousWithinAt
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro γ hγ' ρ h0 hm ht hz s hs
  have hγ := ha.trans_le hγ'.1
  have hg := hγ'.2.trans_lt hb
  have hw' := hw γ hγ'
  have hs' := one_pos.trans_le hs.1
  have hp := p_positive ν h0 hn hm hs'
  let B := Outer.factor hp ((p_smooth ht n hs').of_le (by simp))
  have h1 := first_square hν h0 hn hm hs k B
  have h2 := hsep γ hγ hg _ (first_cont B)
  have h3 := (mul_le_mul_of_nonneg_left h2 hw'.le).trans (test_lower hγ hg hn h0 hm ht hz hs.1 B)
  have hm' : M γ ≤ max 1 D := (le_abs_self _).trans
    ((hD γ hγ').trans (le_max_right _ _))
  have hi : 0 ≤ instant ν n γ (circleModes ν ρ) s := poisson_sign ν hγ hg.le hn _ ht s hs' hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm' hi)
  unfold M
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = w γ * c * (retained n k ^ 2 * ‖circleModes ν ρ k‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_pos hw' hc).le
    _ = 16 * (2 * π) * (w γ * (c * (∫ z, ‖firstTest B z‖^2 ∂ν))) := by ring
    _ ≤ _ := by rw [mul_assoc (16 * (2 * π))]; exact mul_le_mul_of_nonneg_left h3 (by positivity)

end Thermal.Stability.Rate.Leading
