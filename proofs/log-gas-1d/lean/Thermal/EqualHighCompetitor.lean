/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.EqualHighGain

/-!
# A competitor with smaller interaction at fixed marginal
-/

open MeasureTheory Set Real Filter

noncomputable section

namespace Thermal.Flip

private theorem entropy_mono {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p q : X → ℝ} (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hqp : ∀ x, q x ≤ 2 * p x) (hi : Integrable p μ)
    (he : Integrable (fun x => p x * log (p x)) μ) :
    Integrable (fun x => q x * log (q x)) μ := by
  have h₂ : Integrable (fun x => 2 * p x * log (2 * p x)) μ := by
    refine (((hi.mul_const (log 2)).add he).const_mul 2).congr (ae_of_all _ fun x => ?_)
    by_cases hz : p x = 0
    · simp [hz]
    simp only [Pi.add_apply, log_mul two_ne_zero hz]
    ring
  refine (h₂.abs.add (integrable_const 1)).mono' (hq.mul hq.log).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hb := Real.self_sub_one_le_mul_log (hq0 x)
  have h := abs_nonneg (2 * p x * log (2 * p x))
  refine abs_le.mpr ⟨by linarith only [h, hb, hq0 x], ?_⟩
  rcases le_or_gt (q x) 1 with hx | hx
  · have hr := mul_nonpos_of_nonneg_of_nonpos (hq0 x) (log_nonpos (hq0 x) hx)
    linarith only [hr, h]
  have hm := mul_le_mul (hqp x) (log_le_log (one_pos.trans hx) (hqp x))
    (log_nonneg hx.le) ((hq0 x).trans (hqp x))
  exact (hm.trans (le_abs_self _)).trans (le_add_of_nonneg_right one_pos.le)

variable {n : ℕ} (i j : Fin n) (ν : Measure Circle) [ν.IsHaarMeasure]
  {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ}

private theorem same_marginal (hij : i ≠ j) (hP : Measurable P)
    (hp : ∀ x, 0 ≤ P x) (hi : Integrable P (Measure.pi fun _ => ν))
    (hm : HasSummedMarginal (Measure.pi fun _ => ν) ν P ρ) :
    HasSummedMarginal (Measure.pi fun _ => ν) ν (fun x => P x - changePair i j P x) ρ := by
  unfold HasSummedMarginal at hm ⊢
  rw [← hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Measure.ext fun s hs => ?_
  let u := (fun x : Fin n → Circle => x k) ⁻¹' s
  have hu : MeasurableSet u := hs.preimage (measurable_pi_apply k)
  have hq x : 0 ≤ P x - changePair i j P x :=
    sub_nonneg.mpr ((le_abs_self _).trans (change_le i j P hp x))
  have hh := integrable_change i j P ν hP hp hi
  have hq' : Integrable (fun x => P x - changePair i j P x)
      ((Measure.pi fun _ => ν).restrict u) := (hi.sub hh).restrict
  rw [Measure.map_apply (measurable_pi_apply k) hs, Measure.map_apply (measurable_pi_apply k) hs,
    withDensity_apply _ hu, withDensity_apply _ hu,
    ← ofReal_integral_eq_lintegral_ofReal hq' (ae_of_all _ hq),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hp),
    integral_sub hi.restrict hh.restrict, setIntegral_change i j P ν hij k hs, sub_zero]

/-- Every almost everywhere positive joint density with finite entropy and
interaction admits a finite competitor at strictly lower interaction. -/
theorem competitor (hn : 1 < n)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hpos : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 < P x)
    (hm : HasSummedMarginal (Measure.pi fun _ => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ => ν)) :
    let μ := Measure.pi fun _ : Fin n => ν
    ∃ Q : (Fin n → Circle) → ℝ, Measurable Q ∧ (∀ x, 0 ≤ Q x) ∧
      HasSummedMarginal μ ν Q ρ ∧ (∫ x, Q x ∂μ) = 1 ∧
      Integrable (fun x => Q x * log (Q x)) μ ∧ Integrable (fun x => Q x * pairSum x) μ ∧
      (∫ x, Q x * pairSum x ∂μ) < ∫ x, P x * pairSum x ∂μ := by
  let a : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
  let b : Fin n := ⟨1, hn⟩
  have hab : a < b := Nat.zero_lt_one
  let Q x := P x - changePair a b P x
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have hQ : Measurable Q := hP.sub (measurable_change a b P hP)
  have hq x : 0 ≤ Q x := sub_nonneg.mpr ((abs_le.mp (change_le a b P hp x)).2)
  have hb x : Q x ≤ 2 * P x := by
    unfold Q
    linarith only [(abs_le.mp (change_le a b P hp x)).1]
  have hI := int_change_pair a b ν hP hp hH
  have eq (x) : Q x * pairSum x = P x * pairSum x - changePair a b P x * pairSum x :=
    sub_mul _ _ _
  refine ⟨Q, hQ, hq, same_marginal a b ν hab.ne hP hp hi hm, ?_,
    entropy_mono hQ hq hb hi hE, ?_, ?_⟩
  · unfold Q
    rw [integral_sub hi (integrable_change a b P ν hP hp hi), h1,
      integral_change a b P ν hab.ne, sub_zero]
  · simp_rw [eq]
    exact hH.sub hI
  · simp_rw [eq]
    rw [integral_sub hH hI]
    exact sub_lt_self _ (gain a b ν hab hP hp hpos hH)

end Thermal.Flip
