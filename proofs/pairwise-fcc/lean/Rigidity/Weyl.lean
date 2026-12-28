-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib
import Rigidity.Basic
import Rigidity.Mollifier
import Sobolev.DeGiorgi.SobolevSpace.WeakDerivatives

/-!
# Weyl's lemma

If `Ω ⊆ ℝⁿ` is open and `f` is locally integrable on `Ω` with `∫_Ω f Δφ = 0` for all smooth
compactly supported `φ` with `tsupport φ ⊆ Ω` (`WeaklyHarmonic Ω f`), then `f` agrees a.e. on `Ω`
with a smooth classically harmonic function (`weyl`, `weyl_harmonic`).  We also prove the
energy-form variant (`weyl_of_energy`): a function with weak gradient `G` and
`∫_Ω G · ∇φ = 0` is weakly harmonic.

Proof (no mean value property needed).  Let `ψ_ρ(z) = c⁻¹ ρ⁻ⁿ P(|z|²/ρ²)` be a radial mollifier and
`Ψ_ρ(z) = c⁻¹ ρ^(2-n) Q(|z|²/ρ²)` with `Q' = P/2`; then `∂_ρ ψ_ρ = -ρ⁻¹ ΔΨ_ρ`.  Hence
`ρ ↦ (f ∗ ψ_ρ)(x)` has derivative `-ρ⁻¹ ∫ f(y) ΔΨ_ρ(x - y) dy = 0` by weak harmonicity, so it is
constant for small `ρ`.  Its value defines the smooth representative; it is harmonic because
`Δ(f ∗ ψ_ρ) = f ∗ Δψ_ρ` and `ψ_ρ(x - ·)` is a test function; it agrees with `f` a.e. by the
Lebesgue differentiation theorem.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Laplacian ContDiff Convolution

noncomputable section

namespace Rigidity

namespace Weyl

open Rigidity.Mollifier

variable {n : ℕ}

local notation "𝔼" => E n

/-- Radial Laplacian. -/
theorem laplacian_radial {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) (a : ℝ) (x : 𝔼) (y : 𝔼) :
    (Δ (fun y : 𝔼 => R (a * ‖y - x‖ ^ 2))) y =
      2 * a * n * deriv R (a * ‖y - x‖ ^ 2) +
        4 * a ^ 2 * ‖y - x‖ ^ 2 * deriv (deriv R) (a * ‖y - x‖ ^ 2) := by
  have hR1 : Differentiable ℝ R := hR.differentiable (by simp)
  have hR1' : ContDiff ℝ ∞ (deriv R) := (contDiff_infty_iff_deriv.1 hR).2
  have hR2 : Differentiable ℝ (deriv R) := hR1'.differentiable (by simp)
  -- the inner function
  have hq : ∀ z : 𝔼, HasFDerivAt (fun z : 𝔼 => a * ‖z - x‖ ^ 2)
      (a • (2 • (innerSL ℝ (z - x)))) z := by
    intro z
    have h1 : HasFDerivAt (fun z : 𝔼 => z - x) (ContinuousLinearMap.id ℝ 𝔼) z :=
      (hasFDerivAt_id z).sub_const x
    have := (h1.norm_sq).const_mul a
    simpa using this
  have hu : ∀ z : 𝔼, HasFDerivAt (fun z : 𝔼 => R (a * ‖z - x‖ ^ 2))
      ((2 * a * deriv R (a * ‖z - x‖ ^ 2)) • innerSL ℝ (z - x)) z := by
    intro z
    have := (hR1 (a * ‖z - x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt
      (f := fun z : 𝔼 => a * ‖z - x‖ ^ 2) z (hq z)
    refine this.congr_fderiv ?_
    ext w
    simp
    ring
  have hfd : ∀ (z : 𝔼) (v : 𝔼), fderiv ℝ (fun z : 𝔼 => R (a * ‖z - x‖ ^ 2)) z v =
      (2 * a * deriv R (a * ‖z - x‖ ^ 2)) * inner ℝ (z - x) v := by
    intro z v
    rw [(hu z).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hc : ∀ z : 𝔼, HasFDerivAt (fun z : 𝔼 => 2 * a * deriv R (a * ‖z - x‖ ^ 2))
      ((2 * a * deriv (deriv R) (a * ‖z - x‖ ^ 2)) • (a • (2 • (innerSL ℝ (z - x))))) z := by
    intro z
    have := (hR2 (a * ‖z - x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt
      (f := fun z : 𝔼 => a * ‖z - x‖ ^ 2) z (hq z)
    have := this.const_mul (2 * a)
    refine this.congr_fderiv ?_
    ext w
    simp
    ring
  have hcd : ContDiff ℝ 2 (fun z : 𝔼 => R (a * ‖z - x‖ ^ 2)) := by
    have h1 : ContDiff ℝ 2 (fun z : 𝔼 => a * ‖z - x‖ ^ 2) :=
      contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    exact (hR.of_le (by simp)).comp h1
  rw [laplacian_eq_sum_fderiv hcd]
  have hsum : ∀ i : Fin n, fderiv ℝ (fun y => fderiv ℝ (fun z : 𝔼 => R (a * ‖z - x‖ ^ 2)) y
      (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) =
      2 * a * deriv R (a * ‖y - x‖ ^ 2) +
        4 * a ^ 2 * deriv (deriv R) (a * ‖y - x‖ ^ 2) * (y i - x i) ^ 2 := by
    intro i
    simp_rw [hfd]
    have h2 : HasFDerivAt (fun z : 𝔼 => inner ℝ (z - x) (EuclideanSpace.single i (1:ℝ)))
        (innerSL ℝ (EuclideanSpace.single i (1:ℝ))) y := by
      have := (innerSL ℝ (EuclideanSpace.single i (1:ℝ))).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const x)
      have e : (fun z : 𝔼 => inner ℝ (z - x) (EuclideanSpace.single i (1:ℝ))) =
          (innerSL ℝ (EuclideanSpace.single i (1:ℝ))) ∘ (fun z : 𝔼 => id z - x) := by
        funext z
        simp [real_inner_comm]
      rw [e]
      simpa using this
    have := (hc y).mul h2
    rw [show (fun y : 𝔼 => 2 * a * deriv R (a * ‖y - x‖ ^ 2) *
        inner ℝ (y - x) (EuclideanSpace.single i (1:ℝ))) =
        (fun z : 𝔼 => 2 * a * deriv R (a * ‖z - x‖ ^ 2)) *
        (fun z : 𝔼 => inner ℝ (z - x) (EuclideanSpace.single i (1:ℝ))) from rfl, this.fderiv]
    simp [inner_sub_left, EuclideanSpace.inner_single_right]
    ring
  simp_rw [hsum]
  have hn : ‖y - x‖ ^ 2 = ∑ i, (y i - x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hn2 : ∑ i : Fin n, 4 * a ^ 2 * deriv (deriv R) (a * ‖y - x‖ ^ 2) * (y i - x i) ^ 2 =
      4 * a ^ 2 * deriv (deriv R) (a * ‖y - x‖ ^ 2) * ‖y - x‖ ^ 2 := by
    rw [← Finset.mul_sum, ← hn]
  rw [Finset.sum_add_distrib, hn2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Profile functions

These are the profile `fb` and its primitive `Fb` of the common radial bump of
`Rigidity.Mollifier`; the normalising constant is `bumpMass n`.  Weyl's lemma does not need the
profile to be `1` near `0`. -/

/-- Smooth profile `P = fb`: nonnegative, bounded, supported in `[0, 1]`. -/
abbrev P : ℝ → ℝ := fb

/-- Primitive of `P / 2` vanishing on `[1, ∞)`. -/
abbrev Q : ℝ → ℝ := Fb

theorem P_contDiff : ContDiff ℝ ∞ P := fb_contDiff

theorem P_nonneg (s : ℝ) : 0 ≤ P s := fb_nonneg s

theorem P_eq_zero {s : ℝ} (hs : 1 ≤ s) : P s = 0 := fb_eq_zero_of_one_le hs

theorem hasDerivAt_Q (s : ℝ) : HasDerivAt Q (P s / 2) s := by
  have := (Fb_contDiff.differentiable (by simp) s).hasDerivAt
  refine this.congr_deriv ?_
  simp [P, fb]

theorem deriv_Q : deriv Q = fun s => P s / 2 := funext fun s => (hasDerivAt_Q s).deriv

theorem Q_contDiff : ContDiff ℝ ∞ Q := Fb_contDiff

theorem Q_eq_zero {s : ℝ} (hs : 1 ≤ s) : Q s = 0 := Fb_eq_zero hs

theorem deriv_P_contDiff : ContDiff ℝ ∞ (deriv P) := deriv_fb_contDiff

theorem exists_bound_deriv_P : ∃ M : ℝ, ∀ t, |t * deriv P t| ≤ M := exists_bound_deriv_fb

theorem deriv_P_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : deriv P s = 0 :=
  deriv_fb_eq_zero_of_one_le hs

/-! ### The mollifier family -/

/-- The normalising constant. -/
abbrev cP (n : ℕ) : ℝ := bumpMass n

theorem cP_pos [NeZero n] : 0 < cP n := bumpMass_pos

/-- The mollifier of radius `ρ`. -/
def mol (n : ℕ) (ρ : ℝ) (z : E n) : ℝ := (cP n * ρ ^ n)⁻¹ * P ((ρ ^ 2)⁻¹ * ‖z‖ ^ 2)

/-- The potential whose Laplacian is `-ρ ∂_ρ (mol ρ)`. -/
def pot (n : ℕ) (ρ : ℝ) (z : E n) : ℝ :=
  (cP n * ρ ^ n)⁻¹ * ρ ^ 2 * Q ((ρ ^ 2)⁻¹ * ‖z‖ ^ 2)


variable [NeZero n]

omit [NeZero n] in
theorem mol_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {z : 𝔼} (hz : ρ ≤ ‖z‖) : mol n ρ z = 0 := by
  have : 1 ≤ (ρ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith
  simp [mol, P_eq_zero this]

omit [NeZero n] in
theorem pot_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {z : 𝔼} (hz : ρ ≤ ‖z‖) : pot n ρ z = 0 := by
  have : 1 ≤ (ρ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith
  simp [pot, Q_eq_zero this]

theorem mol_nonneg {ρ : ℝ} (hρ : 0 < ρ) (z : 𝔼) : 0 ≤ mol n ρ z :=
  mul_nonneg (inv_nonneg.2 (mul_nonneg cP_pos.le (pow_pos hρ n).le)) (P_nonneg _)

theorem mol_le {ρ : ℝ} (hρ : 0 < ρ) (z : 𝔼) : mol n ρ z ≤ (cP n * ρ ^ n)⁻¹ * fbSup := by
  have := fb_le ((ρ ^ 2)⁻¹ * ‖z‖ ^ 2)
  have h0 : 0 ≤ (cP n * ρ ^ n)⁻¹ := inv_nonneg.2 (mul_nonneg cP_pos.le (pow_pos hρ n).le)
  unfold mol
  nlinarith

omit [NeZero n] in
theorem mol_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (mol n ρ) :=
  contDiff_const.mul (P_contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

omit [NeZero n] in
theorem pot_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (pot n ρ) :=
  contDiff_const.mul (Q_contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

omit [NeZero n] in
theorem hasCompactSupport_mol {ρ : ℝ} (hρ : 0 < ρ) : HasCompactSupport (mol n ρ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : 𝔼) ρ) ?_
  intro z hz
  by_contra h
  exact hz (mol_eq_zero hρ (show ρ < ‖z‖ by simpa [mem_closedBall, dist_zero_right] using h).le)

omit [NeZero n] in
theorem hasCompactSupport_pot {ρ : ℝ} (hρ : 0 < ρ) : HasCompactSupport (pot n ρ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : 𝔼) ρ) ?_
  intro z hz
  by_contra h
  exact hz (pot_eq_zero hρ (show ρ < ‖z‖ by simpa [mem_closedBall, dist_zero_right] using h).le)

theorem integral_mol {ρ : ℝ} (hρ : 0 < ρ) : ∫ z : 𝔼, mol n ρ z = 1 := by
  have h1 : ∫ z : 𝔼, P ((ρ ^ 2)⁻¹ * ‖z‖ ^ 2) = ρ ^ n * cP n := by
    have := Measure.integral_comp_smul (μ := (volume : Measure 𝔼))
      (fun z : 𝔼 => P (‖z‖ ^ 2)) ρ⁻¹
    simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ, mul_pow, inv_pow] at this
    rw [finrank_euclideanSpace_fin] at this
    simp only [inv_inv, abs_of_pos (pow_pos hρ n), smul_eq_mul] at this
    rw [show cP n = ∫ z : 𝔼, P (‖z‖ ^ 2) from rfl, ← this]
  unfold mol
  rw [integral_const_mul, h1]
  have := cP_pos (n := n)
  field_simp

omit [NeZero n] in
/-- Laplacian-like profile. -/
def lapPot (n : ℕ) (ρ : ℝ) (z : E n) : ℝ :=
  (cP n * ρ ^ n)⁻¹ * (n * P ((ρ ^ 2)⁻¹ * ‖z‖ ^ 2) +
    2 * ((ρ ^ 2)⁻¹ * ‖z‖ ^ 2) * deriv P ((ρ ^ 2)⁻¹ * ‖z‖ ^ 2))

omit [NeZero n] in
/-- Radial derivative of the mollifier. -/
def dmol (n : ℕ) (ρ : ℝ) (z : E n) : ℝ := -ρ⁻¹ * lapPot n ρ z

theorem laplacian_pot {ρ : ℝ} (hρ : 0 < ρ) (x y : 𝔼) :
    (Δ (fun y : 𝔼 => pot n ρ (x - y))) y = lapPot n ρ (x - y) := by
  set K : ℝ := (cP n * ρ ^ n)⁻¹ * ρ ^ 2 with hK
  have hR : ContDiff ℝ ∞ (fun s => K * Q s) := contDiff_const.mul Q_contDiff
  have e : (fun y : 𝔼 => pot n ρ (x - y)) =
      fun y : 𝔼 => (fun s => K * Q s) ((ρ ^ 2)⁻¹ * ‖y - x‖ ^ 2) := by
    funext y
    simp [pot, hK, norm_sub_rev x y]
  rw [e, laplacian_radial hR]
  have d1 : ∀ t, deriv (fun s => K * Q s) t = K * (P t / 2) := by
    intro t
    rw [deriv_const_mul _ (Q_contDiff.differentiable (by simp) t), deriv_Q]
  have d2 : ∀ t, deriv (deriv (fun s => K * Q s)) t = K * (deriv P t / 2) := by
    intro t
    have : deriv (fun s => K * Q s) = fun t => K * (P t / 2) := funext d1
    rw [this, deriv_const_mul _ ((P_contDiff.differentiable (by simp)).div_const 2 t),
      deriv_div_const]
  rw [d1, d2, norm_sub_rev y x]
  unfold lapPot
  have : (ρ ^ 2) ≠ 0 := by positivity
  have h2 : ρ ^ n ≠ 0 := by positivity
  have h3 := (cP_pos (n := n)).ne'
  simp only [hK]
  field_simp
  ring

theorem hasDerivAt_mol {ρ : ℝ} (hρ : 0 < ρ) (z : 𝔼) :
    HasDerivAt (fun ρ => mol n ρ z) (dmol n ρ z) ρ := by
  have h1 : HasDerivAt (fun ρ : ℝ => (cP n * ρ ^ n)⁻¹)
      (-(cP n * (n * ρ ^ (n - 1))) / (cP n * ρ ^ n) ^ 2) ρ := by
    have := (((hasDerivAt_pow n ρ).const_mul (cP n))).inv (by have := cP_pos (n := n); positivity)
    exact this
  have h2 : HasDerivAt (fun ρ : ℝ => (ρ ^ 2)⁻¹ * ‖z‖ ^ 2)
      (-(2 * ρ) / (ρ ^ 2) ^ 2 * ‖z‖ ^ 2) ρ := by
    have := ((hasDerivAt_pow 2 ρ).inv (by positivity)).mul_const (‖z‖ ^ 2)
    simpa using this
  have h3 := (P_contDiff.differentiable (by simp) _).hasDerivAt.comp ρ h2
  have h4 := h1.mul h3
  refine h4.congr_deriv ?_
  unfold dmol lapPot
  have : (ρ ^ 2) ≠ 0 := by positivity
  have h2 : ρ ^ n ≠ 0 := by positivity
  have h5 := (cP_pos (n := n)).ne'
  have hn : (n : ℝ) * ρ ^ (n - 1) * ρ = n * ρ ^ n := by
    cases n with
    | zero => simp
    | succ m => simp [pow_succ]; ring
  have hn' : (n : ℝ) * ρ ^ (n - 1) = n * ρ ^ n / ρ := by
    field_simp; linarith
  rw [hn']
  simp only [Function.comp]
  field_simp
  ring

omit [NeZero n] in
theorem dmol_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {z : 𝔼} (hz : ρ ≤ ‖z‖) : dmol n ρ z = 0 := by
  have : 1 ≤ (ρ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith
  simp [dmol, lapPot, P_eq_zero this, deriv_P_eq_zero_of_one_le this]

theorem dmol_bound (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ, ρ₀ / 2 ≤ ρ → ∀ z : 𝔼, |dmol n ρ z| ≤ B := by
  obtain ⟨M, hM⟩ := exists_bound_deriv_P
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨(2 / ρ₀) * (cP n * (ρ₀ / 2) ^ n)⁻¹ * (n * fbSup + 2 * M), by
    have := cP_pos (n := n); have := fbSup_nonneg; positivity, fun ρ hρ z => ?_⟩
  have hρp : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  unfold dmol lapPot
  set t := (ρ ^ 2)⁻¹ * ‖z‖ ^ 2
  have hcpos := cP_pos (n := n)
  have h1 : (cP n * ρ ^ n)⁻¹ ≤ (cP n * (ρ₀ / 2) ^ n)⁻¹ := by
    apply inv_anti₀ (mul_pos hcpos (pow_pos (by positivity) n))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ n) hcpos.le
  have h2 : ρ⁻¹ ≤ 2 / ρ₀ := by
    calc ρ⁻¹ ≤ (ρ₀ / 2)⁻¹ := inv_anti₀ (by positivity) hρ
      _ = 2 / ρ₀ := by rw [inv_div]
  have h3 : |(n : ℝ) * P t + 2 * t * deriv P t| ≤ n * fbSup + 2 * M := by
    calc |(n : ℝ) * P t + 2 * t * deriv P t| ≤ |(n : ℝ) * P t| + |2 * t * deriv P t| :=
          abs_add_le _ _
      _ ≤ n * fbSup + 2 * M := by
        have a1 : |(n : ℝ) * P t| ≤ n * fbSup := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (P_nonneg t)]
          nlinarith [fb_le t, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        have a2 : |2 * t * deriv P t| ≤ 2 * M := by
          rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          linarith [hM t]
        linarith
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hρp), abs_of_pos (inv_pos.2 (by positivity))]
  have h4 : 0 ≤ (n : ℝ) * fbSup + 2 * M := by
    have := fbSup_nonneg; positivity
  calc ρ⁻¹ * ((cP n * ρ ^ n)⁻¹ * |(n : ℝ) * P t + 2 * t * deriv P t|)
      ≤ (2 / ρ₀) * ((cP n * (ρ₀ / 2) ^ n)⁻¹ * (n * fbSup + 2 * M)) := by
        gcongr
    _ = _ := by ring

omit [NeZero n] in
/-- The smoothed value `(H ⋆ ψ_ρ)(x)`. -/
def mollify (n : ℕ) (ρ : ℝ) (H : E n → ℝ) (x : E n) : ℝ := ∫ y, H y * mol n ρ (x - y)

omit [NeZero n] in
theorem integrable_mul_mol {H : 𝔼 → ℝ} (hH : LocallyIntegrable H volume) {ρ : ℝ} (hρ : 0 < ρ)
    (x : 𝔼) : Integrable (fun y => H y * mol n ρ (x - y)) volume := by
  refine hH.integrable_smul_right_of_hasCompactSupport (g := fun y => mol n ρ (x - y)) ?_ ?_
  · exact (mol_contDiff ρ).continuous.comp (continuous_const.sub continuous_id)
  · exact (hasCompactSupport_mol hρ).comp_homeomorph (Homeomorph.subLeft x)

omit [NeZero n] in
theorem dmol_continuous (ρ : ℝ) : Continuous (dmol n ρ) := by
  have h1 := P_contDiff.continuous
  have h2 := deriv_P_contDiff.continuous
  unfold dmol lapPot
  fun_prop

theorem hasDerivAt_mollify {H : 𝔼 → ℝ} (hH : LocallyIntegrable H volume) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (x : 𝔼) :
    HasDerivAt (fun ρ => mollify n ρ H x) (∫ y, H y * dmol n ρ₀ (x - y)) ρ₀ := by
  obtain ⟨B, hB0, hB⟩ := dmol_bound (n := n) ρ₀ hρ₀
  have hs : Metric.ball ρ₀ (ρ₀ / 2) ∈ 𝓝 ρ₀ := ball_mem_nhds _ (by positivity)
  have hint : IntegrableOn H (closedBall x (3 * ρ₀ / 2)) volume :=
    hH.integrableOn_isCompact (isCompact_closedBall _ _)
  have hF'meas : ∀ ρ, AEStronglyMeasurable (fun y => H y * dmol n ρ (x - y)) volume := fun ρ =>
    hH.aestronglyMeasurable.mul
      ((dmol_continuous ρ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun ρ y => H y * mol n ρ (x - y)) (F' := fun ρ y => H y * dmol n ρ (x - y))
    (bound := (closedBall x (3 * ρ₀ / 2)).indicator (fun y => B * ‖H y‖)) hs
    (Eventually.of_forall fun ρ => hH.aestronglyMeasurable.mul
      ((mol_contDiff ρ).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (integrable_mul_mol hH hρ₀ x) (hF'meas ρ₀) ?_ ?_ ?_
  · exact this.2
  · refine Eventually.of_forall fun y ρ hρ => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hρ
    by_cases hy : y ∈ closedBall x (3 * ρ₀ / 2)
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
      have := hB ρ (by linarith) (x - y)
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (H y)]
    · rw [indicator_of_notMem hy]
      have hy' : 3 * ρ₀ / 2 < ‖x - y‖ := by
        rw [mem_closedBall, dist_eq_norm', not_le] at hy
        simpa [norm_sub_rev] using hy
      rw [dmol_eq_zero (by linarith) (by linarith)]
      simp
  · exact (integrable_indicator_iff measurableSet_closedBall).2 (hint.norm.const_mul B)
  · refine Eventually.of_forall fun y ρ hρ => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hρ
    exact (hasDerivAt_mol (n := n) (by linarith) (x - y)).const_mul (H y)

omit [NeZero n] in
/-- The test function `y ↦ pot ρ (x - y)`. -/
theorem pot_testFunction {ρ : ℝ} (hρ : 0 < ρ) (x : 𝔼) :
    ContDiff ℝ ∞ (fun y : 𝔼 => pot n ρ (x - y)) ∧
      HasCompactSupport (fun y : 𝔼 => pot n ρ (x - y)) ∧
      tsupport (fun y : 𝔼 => pot n ρ (x - y)) ⊆ closedBall x ρ := by
  refine ⟨(pot_contDiff ρ).comp (contDiff_const.sub contDiff_id),
    (hasCompactSupport_pot hρ).comp_homeomorph (Homeomorph.subLeft x), ?_⟩
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  by_contra h
  have : ρ ≤ ‖x - y‖ := by
    rw [mem_closedBall, dist_eq_norm', not_le] at h
    simpa [norm_sub_rev] using h.le
  exact hy (pot_eq_zero hρ this)

theorem mollify_indep {H : 𝔼 → ℝ} (hH : LocallyIntegrable H volume) {x : 𝔼} {r : ℝ}
    (hW : ∀ φ : 𝔼 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ closedBall x r →
      ∫ y, H y * (Δ φ) y = 0) :
    ∀ ρ ∈ Ioo 0 r, ∀ ρ' ∈ Ioo 0 r, mollify n ρ H x = mollify n ρ' H x := by
  have hder : ∀ ρ ∈ Ioo 0 r, HasDerivAt (fun ρ => mollify n ρ H x) 0 ρ := by
    intro ρ hρ
    have h := hasDerivAt_mollify hH hρ.1 x
    have h0 : ∫ y, H y * dmol n ρ (x - y) = 0 := by
      obtain ⟨hc, hs, ht⟩ := pot_testFunction (n := n) hρ.1 x
      have := hW _ hc hs (ht.trans (closedBall_subset_closedBall hρ.2.le))
      have e : ∀ y, H y * dmol n ρ (x - y) =
          -ρ⁻¹ * (H y * (Δ (fun y : 𝔼 => pot n ρ (x - y))) y) := by
        intro y
        rw [laplacian_pot hρ.1]
        unfold dmol
        ring
      simp_rw [e]
      rw [integral_const_mul, this, mul_zero]
    rwa [h0] at h
  intro ρ hρ ρ' hρ'
  have := isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun ρ => mollify n ρ H x)
    (isPreconnected_Ioo) (fun ρ hρ => (hder ρ hρ).differentiableAt.differentiableWithinAt)
    (fun ρ hρ => (hder ρ hρ).deriv) hρ hρ'
  exact this

theorem ae_tendsto_mollify {H : 𝔼 → ℝ} (hH : LocallyIntegrable H volume) :
    ∀ᵐ x ∂(volume : Measure 𝔼),
      Tendsto (fun ρ => mollify n ρ H x) (𝓝[>] 0) (𝓝 (H x)) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure 𝔼)).ae_tendsto_average_norm_sub hH]
    with x hx
  have h1 := (hx.comp (Besicovitch.tendsto_filterAt (volume : Measure 𝔼) x))
  set V : ℝ := (volume : Measure 𝔼).real (closedBall (0 : 𝔼) 1) with hV
  have hVpos : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume (0 : 𝔼) one_pos).ne'
      measure_closedBall_lt_top.ne
  have hcpos := cP_pos (n := n)
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have key := tendsto_integral_smul_of_tendsto_average_norm_sub (μ := (volume : Measure 𝔼))
    (a := fun ρ : ℝ => closedBall x ρ) (l := 𝓝[>] (0 : ℝ)) (f := H) (c := H x)
    (g := fun ρ y => mol n ρ (x - y)) (fbSup * V / cP n) h1
    (Eventually.of_forall fun ρ => hH.integrableOn_isCompact (isCompact_closedBall _ _))
    (tendsto_const_nhds.congr' ?_) ?_ ?_
  · refine key.congr fun ρ => ?_
    simp only [smul_eq_mul, mollify]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  · filter_upwards [hpos] with ρ hρ
    rw [integral_sub_left_eq_self (fun z => mol n ρ z) volume x, integral_mol hρ]
  · filter_upwards [hpos] with ρ hρ y hy
    by_contra h
    refine hy (mol_eq_zero hρ ?_)
    rw [mem_closedBall, dist_eq_norm'] at h
    simpa [norm_sub_rev] using (not_le.1 h).le
  · filter_upwards [hpos] with ρ hρ y
    rw [abs_of_nonneg (mol_nonneg hρ _), Measure.addHaar_real_closedBall' volume x hρ.le,
      finrank_euclideanSpace_fin]
    refine (mol_le hρ _).trans (le_of_eq ?_)
    rw [← hV]
    field_simp

omit [NeZero n] in
theorem laplacian_mol (ρ : ℝ) (x y : 𝔼) :
    (Δ (fun y : 𝔼 => mol n ρ (x - y))) y = (Δ (mol n ρ)) (x - y) := by
  set K : ℝ := (cP n * ρ ^ n)⁻¹ with hK
  have hR : ContDiff ℝ ∞ (fun s => K * P s) := contDiff_const.mul P_contDiff
  have e1 : (fun y : 𝔼 => mol n ρ (x - y)) =
      fun y : 𝔼 => (fun s => K * P s) ((ρ ^ 2)⁻¹ * ‖y - x‖ ^ 2) := by
    funext y
    simp [mol, hK, norm_sub_rev x y]
  have e2 : mol n ρ = fun z : 𝔼 => (fun s => K * P s) ((ρ ^ 2)⁻¹ * ‖z - 0‖ ^ 2) := by
    funext z
    simp [mol, hK]
  rw [e1, laplacian_radial hR]
  conv_rhs => rw [e2, laplacian_radial hR]
  rw [norm_sub_rev y x, sub_zero]

omit [NeZero n] in
theorem mol_testFunction {ρ : ℝ} (hρ : 0 < ρ) (x : 𝔼) :
    ContDiff ℝ ∞ (fun y : 𝔼 => mol n ρ (x - y)) ∧
      HasCompactSupport (fun y : 𝔼 => mol n ρ (x - y)) ∧
      tsupport (fun y : 𝔼 => mol n ρ (x - y)) ⊆ closedBall x ρ := by
  refine ⟨(mol_contDiff ρ).comp (contDiff_const.sub contDiff_id),
    (hasCompactSupport_mol hρ).comp_homeomorph (Homeomorph.subLeft x), ?_⟩
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  by_contra h
  have : ρ ≤ ‖x - y‖ := by
    rw [mem_closedBall, dist_eq_norm', not_le] at h
    simpa [norm_sub_rev] using h.le
  exact hy (mol_eq_zero hρ this)

/-! ### Weakly harmonic functions -/

omit [NeZero n] in
/-- `f` is weakly harmonic on `Ω`: `∫_Ω f Δφ = 0` for all smooth compactly supported test
functions `φ` with `tsupport φ ⊆ Ω`. -/
def WeaklyHarmonic (Ω : Set 𝔼) (f : 𝔼 → ℝ) : Prop :=
  ∀ φ : 𝔼 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * (Δ φ) x = 0

omit [NeZero n] in
theorem laplacian_eq_zero_of_notMem_tsupport {φ : 𝔼 → ℝ} {y : 𝔼} (hy : y ∉ tsupport φ) :
    (Δ φ) y = 0 := by
  have h : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hy
  have := (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds
  simpa using this

omit [NeZero n] in
theorem integral_indicator_laplacian {Ω : Set 𝔼} (hΩ : IsOpen Ω) (f : 𝔼 → ℝ) {x : 𝔼} {R : ℝ}
    (hsub : closedBall x R ⊆ Ω) {φ : 𝔼 → ℝ} (hφ : tsupport φ ⊆ closedBall x R) :
    ∫ y, (closedBall x R).indicator f y * (Δ φ) y = ∫ y in Ω, f y * (Δ φ) y := by
  rw [← integral_indicator hΩ.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ closedBall x R
  · beta_reduce
    simp [indicator_of_mem hy, indicator_of_mem (hsub hy)]
  · have h0 : (Δ φ) y = 0 := laplacian_eq_zero_of_notMem_tsupport fun h => hy (hφ h)
    beta_reduce
    rw [indicator_of_notMem hy]
    by_cases hyΩ : y ∈ Ω
    · simp [indicator_of_mem hyΩ, h0]
    · simp [indicator_of_notMem hyΩ]

theorem weak_local {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hw : WeaklyHarmonic Ω f) {x : 𝔼} {R : ℝ} (hsub : closedBall x R ⊆ Ω) :
    LocallyIntegrable ((closedBall x R).indicator f) volume ∧
    ∀ ρ ∈ Ioo 0 R, ∀ ρ' ∈ Ioo 0 R, mollify n ρ ((closedBall x R).indicator f) x =
      mollify n ρ' ((closedBall x R).indicator f) x := by
  have hint : Integrable ((closedBall x R).indicator f) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (hf.integrableOn_compact_subset hsub (isCompact_closedBall _ _))
  have hloc := hint.locallyIntegrable
  refine ⟨hloc, mollify_indep hloc fun φ hφ hc ht => ?_⟩
  rw [integral_indicator_laplacian hΩ f hsub ht]
  exact hw φ hφ hc (ht.trans hsub)

omit [NeZero n] in
/-- `∫_Ω f(y) ψ_ρ(x - y) dy`. -/
def Fv (Ω : Set 𝔼) (f : 𝔼 → ℝ) (ρ : ℝ) (x : 𝔼) : ℝ := ∫ y, Ω.indicator f y * mol n ρ (x - y)

omit [NeZero n] in
theorem Fv_eq_mollify {Ω : Set 𝔼} (f : 𝔼 → ℝ) {c : 𝔼} {R : ℝ} (hsub : closedBall c R ⊆ Ω)
    {x : 𝔼} {ρ : ℝ} (hρ : 0 < ρ) (hxρ : closedBall x ρ ⊆ closedBall c R) :
    Fv Ω f ρ x = mollify n ρ ((closedBall c R).indicator f) x := by
  unfold Fv mollify
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : ρ ≤ ‖x - y‖
  · simp [mol_eq_zero hρ hy]
  · have hy' : y ∈ closedBall x ρ := by
      rw [mem_closedBall, dist_eq_norm']
      simpa [norm_sub_rev] using (not_le.1 hy).le
    have := hxρ hy'
    simp [indicator_of_mem this, indicator_of_mem (hsub this)]

omit [NeZero n] in
open Classical in
/-- The representative: a mollification at a small scale. -/
def gfun (Ω : Set 𝔼) (f : 𝔼 → ℝ) (x : 𝔼) : ℝ :=
  if h : ∃ R > 0, closedBall x R ⊆ Ω then Fv Ω f (h.choose / 2) x else 0

theorem gfun_eq {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hw : WeaklyHarmonic Ω f) {x : 𝔼} {R : ℝ} (hR : 0 < R) (hsub : closedBall x R ⊆ Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) : gfun Ω f x = Fv Ω f ρ x := by
  have h : ∃ R > 0, closedBall x R ⊆ Ω := ⟨R, hR, hsub⟩
  obtain ⟨hR₁, hsub₁⟩ := h.choose_spec
  set R₁ := h.choose
  have hsub₂ : closedBall x (max R R₁) ⊆ Ω := by
    rcases le_total R R₁ with h' | h'
    · rw [max_eq_right h']; exact hsub₁
    · rw [max_eq_left h']; exact hsub
  obtain ⟨-, hind⟩ := weak_local hΩ hf hw hsub₂
  have hR₂ : 0 < max R R₁ := lt_max_of_lt_left hR
  unfold gfun
  simp only [h, ↓reduceDIte]
  rw [Fv_eq_mollify f hsub₂ (by positivity)
    (closedBall_subset_closedBall (by linarith [le_max_right R R₁])),
    hind _ ⟨by positivity, by linarith [le_max_right R R₁]⟩ ρ
      ⟨hρ, by linarith [le_max_left R R₁]⟩,
    Fv_eq_mollify f hsub₂ hρ (closedBall_subset_closedBall (by linarith [le_max_left R R₁]))]

omit [NeZero n] in
theorem exists_closedBall_subset {Ω : Set 𝔼} (hΩ : IsOpen Ω) {x : 𝔼} (hx : x ∈ Ω) :
    ∃ R > 0, closedBall x R ⊆ Ω := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hΩ x hx
  exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans h⟩

theorem gfun_local {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hw : WeaklyHarmonic Ω f) {x₀ : 𝔼} {R : ℝ} (hR : 0 < R) (hsub : closedBall x₀ R ⊆ Ω) :
    ∀ x ∈ ball x₀ (R / 4), gfun Ω f x = conv ((closedBall x₀ R).indicator f) (mol n (R / 4)) x := by
  intro x hx
  have hx' : dist x x₀ < R / 4 := hx
  have h1 : closedBall x (R / 2) ⊆ closedBall x₀ R := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle y x x₀, mem_closedBall.1 hy]
  rw [gfun_eq hΩ hf hw (R := R / 2) (by positivity) (h1.trans hsub) (ρ := R / 4) (by positivity)
    (by linarith), Fv_eq_mollify f hsub (by positivity)
    ((closedBall_subset_closedBall (by linarith)).trans h1)]
  rfl

theorem contDiffOn_gfun {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hw : WeaklyHarmonic Ω f) :
    ContDiffOn ℝ ∞ (gfun Ω f) Ω := by
  intro x₀ hx₀
  obtain ⟨R, hR, hsub⟩ := exists_closedBall_subset hΩ hx₀
  obtain ⟨hloc, -⟩ := weak_local hΩ hf hw hsub
  have hev : gfun Ω f =ᶠ[𝓝 x₀] conv ((closedBall x₀ R).indicator f) (mol n (R / 4)) := by
    filter_upwards [ball_mem_nhds x₀ (by positivity : 0 < R / 4)] with x hx
    exact gfun_local hΩ hf hw hR hsub x hx
  have hcd := contDiff_conv hloc (mol_contDiff (n := n) (R / 4))
    (hasCompactSupport_mol (by positivity))
  exact (hcd.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

theorem laplacian_gfun {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hw : WeaklyHarmonic Ω f) {x₀ : 𝔼} (hx₀ : x₀ ∈ Ω) :
    (Δ (gfun Ω f)) x₀ = 0 := by
  obtain ⟨R, hR, hsub⟩ := exists_closedBall_subset hΩ hx₀
  obtain ⟨hloc, -⟩ := weak_local hΩ hf hw hsub
  have hev : gfun Ω f =ᶠ[𝓝 x₀] conv ((closedBall x₀ R).indicator f) (mol n (R / 4)) := by
    filter_upwards [ball_mem_nhds x₀ (by positivity : 0 < R / 4)] with x hx
    exact gfun_local hΩ hf hw hR hsub x hx
  rw [InnerProductSpace.laplacian_congr_nhds hev |>.eq_of_nhds,
    laplacian_conv hloc (mol_contDiff (n := n) (R / 4)) (hasCompactSupport_mol (by positivity))]
  obtain ⟨hc, hs, ht⟩ := mol_testFunction (n := n) (ρ := R / 4) (by positivity) x₀
  have := integral_indicator_laplacian hΩ f hsub
    (ht.trans (closedBall_subset_closedBall (by linarith)))
  simp_rw [← laplacian_mol] 
  rw [this]
  exact hw _ hc hs (ht.trans ((closedBall_subset_closedBall (by linarith)).trans hsub))

theorem gfun_ae_local {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hw : WeaklyHarmonic Ω f) {x₀ : 𝔼} (hx₀ : x₀ ∈ Ω) :
    ∃ U ∈ 𝓝 x₀, ∀ᵐ y ∂(volume : Measure 𝔼), y ∈ U → gfun Ω f y = f y := by
  obtain ⟨R, hR, hsub⟩ := exists_closedBall_subset hΩ hx₀
  obtain ⟨hloc, -⟩ := weak_local hΩ hf hw hsub
  refine ⟨ball x₀ (R / 4), ball_mem_nhds _ (by positivity), ?_⟩
  filter_upwards [ae_tendsto_mollify hloc] with y hy hyU
  have hyU' : dist y x₀ < R / 4 := hyU
  have h1 : closedBall y (R / 2) ⊆ closedBall x₀ R := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z y x₀, mem_closedBall.1 hz]
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), mollify n ρ ((closedBall x₀ R).indicator f) y =
      gfun Ω f y := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < R / 2)] with ρ hρ
    rw [gfun_eq hΩ hf hw (R := R / 2) (by positivity) (h1.trans hsub) hρ.1 hρ.2,
      Fv_eq_mollify f hsub hρ.1 ((closedBall_subset_closedBall (by linarith [hρ.2])).trans h1)]
  have hy0 : (closedBall x₀ R).indicator f y = f y :=
    indicator_of_mem (by rw [mem_closedBall]; linarith) _
  rw [hy0] at hy
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)) hy

theorem gfun_ae_eq {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hw : WeaklyHarmonic Ω f) :
    gfun Ω f =ᵐ[volume.restrict Ω] f := by
  choose! U hU hae using fun x (hx : x ∈ Ω) => gfun_ae_local hΩ hf hw hx
  obtain ⟨t, htΩ, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := Ω) (f := U) (fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx))
  have h1 : ∀ᵐ y ∂(volume : Measure 𝔼), ∀ x ∈ t, y ∈ U x → gfun Ω f y = f y :=
    (ae_ball_iff htc).2 fun x hx => hae x (htΩ hx)
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [h1] with y hy hyΩ
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hyΩ)
  exact hy x hx hyx

omit [NeZero n] in
/-- **Weyl's lemma.**  (The case `n = 0` is trivial; the mollifier argument needs `NeZero n`.) -/
theorem weyl {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hw : WeaklyHarmonic Ω f) :
    ∃ g : 𝔼 → ℝ, g =ᵐ[volume.restrict Ω] f ∧ ContDiffOn ℝ ∞ g Ω ∧ ∀ x ∈ Ω, (Δ g) x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨f, Filter.EventuallyEq.rfl, ?_, fun x _ => ?_⟩
    · have : f = fun _ => f 0 := funext fun x => by rw [Subsingleton.elim x 0]
      rw [this]
      exact contDiffOn_const
    · simp [laplacian_eq_sum]
  · have : NeZero n := ⟨hn.ne'⟩
    exact ⟨gfun Ω f, gfun_ae_eq hΩ hf hw, contDiffOn_gfun hΩ hf hw,
      fun _ hx => laplacian_gfun hΩ hf hw hx⟩

omit [NeZero n] in
/-- Classical harmonicity in the sense of Mathlib. -/
theorem weyl_harmonic {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hw : WeaklyHarmonic Ω f) :
    ∃ g : 𝔼 → ℝ, g =ᵐ[volume.restrict Ω] f ∧ ContDiffOn ℝ ∞ g Ω ∧
      InnerProductSpace.HarmonicOnNhd g Ω := by
  obtain ⟨g, hg, hcd, hlap⟩ := weyl hΩ hf hw
  refine ⟨g, hg, hcd, fun x hx => ⟨?_, ?_⟩⟩
  · exact ((hcd x hx).contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)
  · filter_upwards [hΩ.mem_nhds hx] with y hy using hlap y hy

omit [NeZero n] in
theorem locallyIntegrableOn_of_memLp {Ω : Set 𝔼} {f : 𝔼 → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) : LocallyIntegrableOn f Ω volume := by
  have := hf.locallyIntegrable (by norm_num)
  exact locallyIntegrableOn_of_locallyIntegrable_restrict this

omit [NeZero n] in
theorem integrableOn_mul_testFunction {Ω : Set 𝔼} {f : 𝔼 → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hΩ : IsOpen Ω) {ψ : 𝔼 → ℝ} (hψ : Continuous ψ)
    (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ Ω) :
    IntegrableOn (fun x => f x * ψ x) Ω volume := by
  have h1 : IntegrableOn (fun x => f x * ψ x) (tsupport ψ) volume :=
    (hf.integrableOn_compact_subset ht hs).mul_continuousOn hψ.continuousOn hs
  refine h1.of_forall_sdiff_eq_zero hΩ.measurableSet fun x hx => ?_
  have : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx.2
  simp [this]

omit [NeZero n] in
/-- Energy formulation implies the distributional one: if `f` has weak gradient `G` and
`∫_Ω G · ∇φ = 0` for all test functions, then `f` is weakly harmonic. -/
theorem weaklyHarmonic_of_energy {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ} {G : 𝔼 → 𝔼}
    (hf : LocallyIntegrableOn f Ω volume) (hG : ∀ i, LocallyIntegrableOn (fun x => G x i) Ω volume)
    (hgrad : DeGiorgi.HasWeakGrad G f Ω)
    (hE : ∀ φ : 𝔼 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, ∑ i, G x i * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0) :
    WeaklyHarmonic Ω f := by
  intro φ hφ hc ht
  have hφ1 : ∀ i : Fin n, ContDiff ℝ ∞ (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) :=
    fun i => contDiff_fderiv_apply hφ _
  have hφ2 : ∀ i : Fin n, ContDiff ℝ ∞ (fun z => fderiv ℝ
      (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) z (EuclideanSpace.single i 1)) :=
    fun i => contDiff_fderiv_apply (hφ1 i) _
  have hc1 : ∀ i : Fin n, HasCompactSupport (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) :=
    fun i => hc.fderiv_apply (𝕜 := ℝ) _
  have ht1 : ∀ i : Fin n,
      tsupport (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) ⊆ Ω :=
    fun i => (tsupport_fderiv_apply_subset ℝ _).trans ht
  have hc2 : ∀ i : Fin n, HasCompactSupport (fun z => fderiv ℝ
      (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) z (EuclideanSpace.single i 1)) :=
    fun i => (hc1 i).fderiv_apply (𝕜 := ℝ) _
  have ht2 : ∀ i : Fin n, tsupport (fun z => fderiv ℝ
      (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) z (EuclideanSpace.single i 1)) ⊆ Ω :=
    fun i => (tsupport_fderiv_apply_subset ℝ _).trans (ht1 i)
  have e1 : ∀ x, (Δ φ) x = ∑ i : Fin n, fderiv ℝ
      (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) :=
    fun x => laplacian_eq_sum_fderiv (hφ.of_le (by simp)) x
  simp_rw [e1, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrableOn_mul_testFunction hf hΩ (hφ2 i).continuous
    (hc2 i) (ht2 i)]
  have e2 : ∀ i : Fin n, ∫ x in Ω, f x * fderiv ℝ
      (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      -∫ x in Ω, G x i * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    fun i => hgrad i _ (hφ1 i) (hc1 i) (ht1 i)
  simp_rw [e2]
  have := hE φ hφ hc ht
  rw [integral_finsetSum _ fun i _ => integrableOn_mul_testFunction (hG i) hΩ
    (hφ1 i).continuous (hc1 i) (ht1 i)] at this
  rw [Finset.sum_neg_distrib, this, neg_zero]

omit [NeZero n] in
/-- Weyl's lemma for an `H¹`-type weakly harmonic function (energy formulation). -/
theorem weyl_of_energy {Ω : Set 𝔼} (hΩ : IsOpen Ω) {f : 𝔼 → ℝ} {G : 𝔼 → 𝔼}
    (hf : LocallyIntegrableOn f Ω volume) (hG : ∀ i, LocallyIntegrableOn (fun x => G x i) Ω volume)
    (hgrad : DeGiorgi.HasWeakGrad G f Ω)
    (hE : ∀ φ : 𝔼 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, ∑ i, G x i * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0) :
    ∃ g : 𝔼 → ℝ, g =ᵐ[volume.restrict Ω] f ∧ ContDiffOn ℝ ∞ g Ω ∧
      InnerProductSpace.HarmonicOnNhd g Ω :=
  weyl_harmonic hΩ hf (weaklyHarmonic_of_energy hΩ hf hG hgrad hE)

end Weyl
end Rigidity
