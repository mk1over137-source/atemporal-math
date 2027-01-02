/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Sharp
public import Thermal.StabDefs

@[expose] public section

/-!
# Joint entropy controls distance to the circular ensemble

For the sharp factor two, compare the centred entropy density to a rational
function with the same derivatives through order three at one. Its error has
second derivative (x − 1)² (x + 8) / (x (x + 2)³). Completing the square before
integration avoids dividing by a possibly vanishing density.
-/

open MeasureTheory Real Filter Set

noncomputable section

namespace Thermal.Stability

private def remainder (x : ℝ) : ℝ :=
  x * log x - x + 1 - 3 / 2 * ((x - 1)^2 / (x + 2))

private def slope (x : ℝ) : ℝ :=
  log x - 3 / 2 + (27 / 2) / (x + 2)^2

private theorem remainder_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt remainder (slope x) x := by
  have hid := hasDerivAt_id' x
  have he := ((hid.fun_mul (hasDerivAt_log hx.ne')).fun_sub hid).add_const 1
  have hr := (((hid.sub_const 1).fun_pow 2).fun_div (hid.add_const 2)
    (show x + 2 ≠ 0 by positivity)).const_mul (3 / 2)
  convert he.fun_sub hr using 1
  · rfl
  unfold slope
  field_simp
  ring

private theorem slope_mono : MonotoneOn slope (Ioi 0) := by
  let d (x : ℝ) := (x - 1)^2 * (x + 8) / (x * (x + 2)^3)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt slope (d x) x := by
    have hr := (hasDerivAt_const x (27 / 2 : ℝ)).fun_div
      (((hasDerivAt_id' x).add_const 2).fun_pow 2) (show (x + 2)^2 ≠ 0 by positivity)
    convert ((hasDerivAt_log hx.ne').sub_const (3 / 2)).fun_add hr using 1
    · rfl
    unfold d
    field_simp
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Ioi _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx' : 0 < x := interior_subset hx
  unfold d
  positivity

private theorem remainder_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ remainder x := by
  have h1 : slope 1 = 0 := by norm_num [slope]
  have h0 : remainder 1 = 0 := by norm_num [remainder]
  rw [← h0]
  rcases le_total x 1 with h | h
  · have hi (y) (hy : y ∈ Icc x 1) := remainder_deriv (hx.trans_le hy.1)
    have ha : AntitoneOn remainder (Icc x 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope) (convex_Icc _ _)
        (fun y hy => (hi y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hi y (interior_subset hy)).hasDerivWithinAt) ?_
      intro y hy
      have hy' := interior_subset hy
      exact (slope_mono (hx.trans_le hy'.1) (show (0 : ℝ) < 1 from one_pos) hy'.2).trans_eq h1
    exact ha (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have hi (y) (hy : y ∈ Ici (1 : ℝ)) := remainder_deriv (one_pos.trans_le hy)
  have hm : MonotoneOn remainder (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope) (convex_Ici _)
      (fun y hy => (hi y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hi y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' : 1 ≤ y := interior_subset hy
    exact h1.ge.trans (slope_mono (show (0 : ℝ) < 1 from one_pos) (one_pos.trans_le hy') hy')
  exact hm (mem_Ici.mpr le_rfl) h h

private theorem scalar_gap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    3 * (p - q)^2 ≤ 2 * (p + 2 * q) * (p * log (p / q) - p + q) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    nlinarith [sq_nonneg q]
  have he {x : ℝ} (hx : 0 < x) : 3 * (x - 1)^2 ≤ 2 * (x + 2) * (x * log x - x + 1) := by
    have hr := remainder_nonneg hx
    unfold remainder at hr
    field_simp at hr
    linarith only [hr]
  have hs := he (div_pos h hq)
  field_simp at hs
  linarith only [hs]

private theorem scalar_pinsker {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (t : ℝ) :
    t * |p - q| ≤ p * log (p / q) - p + q + t^2 / 6 * (p + 2 * q) := by
  apply le_of_mul_le_mul_left _ (show 0 < p + 2 * q by positivity)
  have hs := sq_nonneg (3 * |p - q| - t * (p + 2 * q))
  rw [sub_sq, mul_pow, sq_abs] at hs
  linarith only [hs, scalar_gap hp hq]

private theorem density_pinsker {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P Q : X → ℝ} (hp : ∀ x, 0 ≤ P x) (hq : ∀ᵐ x ∂μ, 0 < Q x)
    (h1 : ∫ x, P x ∂μ = 1) (h2 : ∫ x, Q x ∂μ = 1)
    (hL : Integrable (fun x => P x * log (P x / Q x)) μ) :
    (∫ x, |P x - Q x| ∂μ)^2 ≤ 2 * (∫ x, P x * log (P x / Q x) ∂μ) := by
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have hj := Integrable.of_integral_ne_zero (h2.trans_ne one_ne_zero)
  let t := ∫ x, |P x - Q x| ∂μ
  have h := integral_mono_ae (((hi.sub' hj).abs).const_mul t)
    (((hL.sub' hi).add hj).add ((hi.add (hj.const_mul 2)).const_mul (t^2 / 6)))
    (hq.mono fun x hx => scalar_pinsker (hp x) hx t)
  erw [integral_const_mul, integral_add ((hL.sub' hi).add hj)
    ((hi.add (hj.const_mul 2)).const_mul (t^2 / 6)),
    integral_add (hL.sub' hi) hj, integral_sub hL hi,
    integral_const_mul, integral_add hi (hj.const_mul 2),
    integral_const_mul, h1, h2] at h
  unfold t at h
  linarith only [h]

/-- The expanded joint entropy equals the relative entropy integral in the
fixed frame. Coincidences of two particles occur only on a null set. -/
theorem joint_eq_integral (ν : Measure Circle) [ν.IsHaarMeasure] {n : ℕ} (γ : ℝ)
    {P : (Fin n → Circle) → ℝ}
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν)) :
    let μ := Measure.pi fun _ : Fin n => ν
    let f x := P x * log (P x / Sharp.P n γ x)
    Integrable f μ ∧ joint ν γ P = ∫ x, f x ∂μ := by
  let μ := Measure.pi fun _ : Fin n => ν
  let _ := Weighted.haar_nullSingleton ν
  have heq : (fun x => P x * log (P x / Sharp.P n γ x)) =ᵐ[μ]
      fun x => P x * log (P x) - (P x * Sharp.D n γ - 2 * γ * (P x * pairSum x)) := by
    filter_upwards [distinct_ae ν] with x hx
    by_cases hp : P x = 0
    · simp [hp]
    have hq : 0 < Sharp.P n γ x := by
      have := chordProduct_pos hx
      unfold Sharp.P
      positivity
    rw [log_div hp hq.ne', Sharp.log_P γ hx]
    ring
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have ha := hi.mul_const (Sharp.D n γ)
  have hb := hH.const_mul (2 * γ)
  refine ⟨(hE.sub' (ha.sub' hb)).congr heq.symm, ?_⟩
  dsimp only [joint]
  rw [integral_congr_ae heq, integral_sub hE (ha.sub' hb), integral_sub ha hb, integral_mul_const,
    integral_const_mul, h1, one_mul, Sharp.D]
  ring

/-- Sharp Pinsker bound in the fixed frame. The ensemble density `Sharp.P`
is normalised relative to product Haar measure with one-site mass 2π. -/
theorem joint_pinsker (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {P : (Fin n → Circle) → ℝ}
    (hp : ∀ x, 0 ≤ P x)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν)) :
    (∫ x, |P x - Sharp.P n γ x| ∂Measure.pi (fun _ : Fin n => ν)) ^ 2 ≤
      2 * joint ν γ P := by
  let μ := Measure.pi fun _ : Fin n => ν
  let _ := Weighted.haar_nullSingleton ν
  have hq : ∀ᵐ x ∂μ, 0 < Sharp.P n γ x := by
    filter_upwards [distinct_ae ν] with x hx
    have := chordProduct_pos hx
    unfold Sharp.P
    positivity
  obtain ⟨hL, he⟩ := joint_eq_integral ν γ h1 hE hH
  rw [he]
  exact density_pinsker hp hq h1 (Sharp.P_mass ν hν n hγ) hL

end Thermal.Stability
