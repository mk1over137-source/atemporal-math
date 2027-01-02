/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabDefs

@[expose] public section

/-!
# Marginal entropy controls the distance to uniformity

The Hellinger estimate first bounds the square of the difference of the
square roots. A scalar square completion then controls total variation.
-/

open Real MeasureTheory Set

noncomputable section

namespace Thermal.Stability

/-- Hellinger lower bound for a nonnegative weight versus a positive reference. -/
theorem sqrt_gap_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    (√a - √c) ^ 2 ≤ a * log (a / c) - a + c := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, sq_sqrt hc.le]
  have ha' := sqrt_pos_of_pos h
  have hc' := sqrt_pos_of_pos hc
  have hl := log_le_sub_one_of_pos (div_pos hc' ha')
  rw [log_div hc'.ne' ha'.ne', log_sqrt hc.le, log_sqrt h.le] at hl
  have he : a * (√c / √a) = √a * √c := by
    rw [← mul_div_assoc, div_eq_iff ha'.ne']
    nlinarith only [congrArg (· * √c) (sq_sqrt ha)]
  have hi := mul_le_mul_of_nonneg_left hl ha
  rw [log_div h.ne' hc.ne']
  nlinarith only [hi, he, sq_sqrt ha, sq_sqrt hc.le]

private theorem entropy_test {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (t : ℝ) :
    t * |x - c| ≤ (x * log (x / c) - x + c) + t ^ 2 / 2 * (x + c) := by
  have he : |x - c| = |√x - √c| * (√x + √c) := by
    conv_rhs => rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg x) (sqrt_nonneg c)), ← abs_mul,
      mul_comm, ← sq_sub_sq, sq_sqrt hx, sq_sqrt hc.le]
  have hsq : (√x + √c) ^ 2 ≤ 2 * (x + c) := by
    nlinarith only [sq_nonneg (√x - √c), sq_sqrt hx, sq_sqrt hc.le]
  have ht := mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
  have hal : |√x - √c| ^ 2 ≤ x * log (x / c) - x + c := by
    rw [sq_abs]
    exact sqrt_gap_le hx hc
  rw [he]
  nlinarith only [hal, ht, sq_nonneg (2 * |√x - √c| - t * (√x + √c))]

/-- The normalized marginal entropy as an integral of centred terms. -/
theorem marginal_integral (ν : Measure Circle) [IsFiniteMeasure ν]
    (hν : ν.real univ = 2 * π) {n : ℕ} (hn : 0 < n) {ρ : Circle → ℝ}
    (hm : ∫ z, ρ z ∂ν = n)
    (hS : Integrable (fun z => ρ z * log (ρ z)) ν) :
    let c := (n : ℝ) / (2 * π)
    let g z := ρ z * log (ρ z / c) - ρ z + c
    Integrable g ν ∧ (∫ z, g z ∂ν) = marginal ν n ρ := by
  let c := (n : ℝ) / (2 * π)
  have hc : 0 < c := by unfold c; positivity
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have hL : Integrable (fun z => ρ z * log (ρ z / c)) ν ∧
      (∫ z, ρ z * log (ρ z / c) ∂ν) = marginal ν n ρ := by
    have he : (fun z => ρ z * log (ρ z / c)) =
        fun z => ρ z * log (ρ z) - ρ z * log c := by
      funext z
      by_cases hz : ρ z = 0
      · simp [hz]
      rw [log_div hz hc.ne', mul_sub]
    rw [he]
    refine ⟨hS.sub' (hi.mul_const _), ?_⟩
    rw [integral_sub hS (hi.mul_const _), integral_mul_const, hm]
    rfl
  have hsub := hL.1.sub' hi
  dsimp only
  refine ⟨hsub.add (integrable_const c), ?_⟩
  rw [integral_add hsub (integrable_const c), integral_sub hL.1 hi, integral_const, hν,
    smul_eq_mul, hm, hL.2, show 2 * π * c = n by unfold c; field_simp, sub_add_cancel]

/-- A Pinsker estimate with constant four for the mass-n intensity. -/
theorem marginal_pinsker (ν : Measure Circle) [IsFiniteMeasure ν]
    (hν : ν.real univ = 2 * π) {n : ℕ} (hn : 0 < n) {ρ : Circle → ℝ}
    (h0 : ∀ z, 0 ≤ ρ z) (hm : ∫ z, ρ z ∂ν = n)
    (hS : Integrable (fun z => ρ z * log (ρ z)) ν) :
    (∫ z, |ρ z - n / (2 * π)| ∂ν) ^ 2 ≤ 4 * n * marginal ν n ρ := by
  let c := (n : ℝ) / (2 * π)
  have hc : 0 < c := by unfold c; positivity
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  let t := (∫ z, |ρ z - c| ∂ν) / (2 * n)
  obtain ⟨hg, hg'⟩ := marginal_integral ν hν hn hm hS
  have ha : Integrable (fun z => ρ z + c) ν := hi.add (integrable_const c)
  have hb := integral_mono (((hi.sub' (integrable_const c)).abs).const_mul t)
    (hg.add (ha.const_mul (t ^ 2 / 2))) fun z => entropy_test (h0 z) hc t
  change (∫ z, t * |ρ z - c| ∂ν) ≤ ∫ z, (ρ z * log (ρ z / c) - ρ z + c) +
    t ^ 2 / 2 * (ρ z + c) ∂ν at hb
  rw [integral_const_mul, integral_add hg (ha.const_mul _), hg', integral_const_mul,
    integral_add hi (integrable_const c), hm, integral_const, hν, smul_eq_mul,
    show 2 * π * c = n by unfold c; field_simp] at hb
  change (∫ z, |ρ z - c| ∂ν) ^ 2 ≤ _
  unfold t at hb
  field_simp at hb
  linarith only [hb]

end Thermal.Stability
