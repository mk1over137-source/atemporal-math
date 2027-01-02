/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularLaw
public import Thermal.PoissonTime
public import Thermal.Normalization

@[expose] public section

/-!
# The partition rate from a raw weighted integral

The reference ensemble differs from the chord measure by one positive
constant. It cancels between the partition function and the integrated
score. We use the continuity of the score at each positive time.
-/

open MeasureTheory Real
noncomputable section
namespace Thermal.Angle

variable {n : ℕ} (ν : Measure Circle) {γ : ℝ}
  {t : ℕ → ℂ} {s : ℝ} {f : Boundary n}

private theorem law_scale (hγ : 0 ≤ γ) (C : ℝ) (f : Boundary n) (h : (Fin n → Circle) → ℝ) :
    (∫ x, ‖f x‖ ^ 2 * h x ∂ensemble ν chordProduct γ C) =
      exp (-C) / ((2 * π) ^ (1 - γ)) ^ n * ∫ x, h x ∂law ν γ f := by
  let c := exp (-C) / ((2 * π) ^ (1 - γ)) ^ n
  have hm : Measurable (fun x : Fin n → Circle => c * chordProduct x ^ (2 * γ)) :=
    (Weighted.continuous_weight hγ).measurable.const_mul c
  have hp (x : Fin n → Circle) : 0 ≤ c * chordProduct x ^ (2 * γ) :=
    mul_nonneg (by unfold c; positivity) (Real.rpow_nonneg (chordProduct_nonneg x) _)
  rw [ensemble, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), law_integral ν hγ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp x), smul_eq_mul]
  simp only [c, mul_assoc]

/-- The normalization cancels for every choice of the real reference cost. -/
theorem rate_eq_law (hγ : 0 ≤ γ) (C : ℝ) {V V' p p' : ℝ → Circle → ℝ}
    (hf : ∀ x, ‖f x‖ ^ 2 = tilt γ V p s x) :
    logPartitionRate (ensemble ν (chordProduct (n := n)) γ C) γ V V' p p' s =
      (∫ x, score γ V' p p' s x ∂law ν γ f) / (law ν γ f).real Set.univ := by
  have h := law_scale ν hγ C f (fun _ => 1)
  have h' := law_scale ν hγ C f (score γ V' p p' s)
  simp only [mul_one, hf, integral_const, smul_eq_mul] at h
  simp only [hf] at h'
  unfold logPartitionRate partition
  simp_rw [div_mul_eq_mul_div, integral_div, h, h']
  exact mul_div_mul_left _ _ (by positivity)

theorem score_continuous (γ : ℝ)
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2) (hs : 0 < s)
    (hp : ∀ z, 0 < Poisson.p n t s z) :
    Continuous (score (n := n) γ (Poisson.V' t) (Poisson.p n t) (Poisson.p' n t) s) := by
  have hc (m : ℕ) : Continuous (Poisson.field t m s) :=
    continuous_iff_continuousAt.mpr fun x =>
      (Poisson.field_cont ht m (z := (s, x)) hs).comp (continuousAt_const.prodMk continuousAt_id)
  change Continuous (fun x : Fin n → Circle =>
    score γ (Poisson.V' t) (Poisson.p n t) (Poisson.p' n t) s x)
  simp_rw [score, Poisson.V'_eq, Poisson.p'_eq]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_const.mul ((hc 1).comp (continuous_apply i)).neg).add
    (continuous_const.mul ((continuous_const.mul ((hc 2).comp (continuous_apply i))).neg.div
      ((Poisson.p_continuous ht n s).comp (continuous_apply i)) (fun _ => (hp _).ne')))

private theorem mean_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {h : X → ℝ} (hi : Integrable h μ) {a : ℝ} (ha : 0 ≤ a)
    (H : (∫ x, -h x / 2 - a ∂μ) ≤ 0) :
    0 ≤ (∫ x, h x ∂μ) / μ.real Set.univ + 2 * a := by
  by_cases hz : μ.real Set.univ = 0
  · rw [hz, div_zero, zero_add]
    positivity
  rw [integral_sub (show Integrable (fun x => -h x / 2) μ from hi.neg.div_const _) (integrable_const _),
    integral_div, integral_neg, integral_const, smul_eq_mul] at H
  rw [div_add' _ _ _ hz]
  exact div_nonneg (by linarith only [H]) measureReal_nonneg

/-- Convert the degree estimate under the unnormalized law into the
nonnegative rate for the circular ensemble. -/
theorem rate_nonneg [IsFiniteMeasure ν] (hγ : 0 ≤ γ)
    (ht : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2) (hs : 0 < s)
    (hp : ∀ z, 0 < Poisson.p n t s z)
    (hf : ∀ x, ‖f x‖ ^ 2 = tilt γ (Poisson.V t) (Poisson.p n t) s x)
    (H : (∫ x, -score γ (Poisson.V' t) (Poisson.p n t) (Poisson.p' n t) s x / 2 -
      γ * ∑' k, ‖radialMode t s k‖ ^ 2 ∂law ν γ f) ≤ 0) :
    0 ≤ logPartitionRate (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)) γ
      (Poisson.V t) (Poisson.V' t) (Poisson.p n t) (Poisson.p' n t) s +
      2 * γ * ∑' k, ‖radialMode t s k‖ ^ 2 := by
  let := law_finite ν hγ f
  rw [rate_eq_law ν hγ _ hf, mul_assoc 2 γ]
  have hi := (score_continuous γ ht hs hp).integrable_of_hasCompactSupport
    (μ := law ν γ f) (HasCompactSupport.of_compactSpace _)
  exact mean_nonneg hi (mul_nonneg hγ (tsum_nonneg fun _ => sq_nonneg _)) H

end Thermal.Angle
