/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularSum

@[expose] public section

/-!
# The integrated score inequality from analytic trials
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Outer Thermal.Poisson Filter

variable {t : ℕ → ℂ} {s γ : ℝ}

theorem integral_test (ν : Measure Circle) [IsFiniteMeasure ν]
    (hγ : 0 ≤ γ) (B : Factor (p n t s)) (f : Boundary n) (k : ℕ)
    {u : Fin n → Boundary n}
    (hu : ∀ i (x : Fin n → Circle), (x i : ℂ)^(k+1) * u i x = ratioTerm B (x i) k) :
    Continuous (earning γ B k) ∧
    trial ν γ f (f * ContinuousMap.const _ (radialMode t s k)) (fun i => f * u i) k =
      ∫ x, earning γ B k x ∂law ν γ f := by
  let := law_finite ν hγ f
  have hc : Continuous (collective (n := n) (radialMode t s k) k) := by
    unfold collective
    fun_prop
  have hv (i : Fin n) : Continuous fun x : Fin n → Circle => gain (ratioTerm B (x i) k) := by
    simp_rw [← hu i]
    unfold gain
    fun_prop
  have hh := continuous_finsetSum Finset.univ fun i _ => hv i
  refine ⟨(continuous_const.mul hc).add (continuous_const.mul hh), ?_⟩
  rw [trial_scalar ν hγ _ _ _ _ (fun z => ratioTerm B z k) hu]
  unfold earning
  rw [integral_add, integral_const_mul, integral_const_mul, integral_finsetSum]
  · intro i _
    exact (hv i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  · exact (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _

theorem integrated_limit (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ]
    (γ : ℝ) (hs : 0 < s) (ht : Summable fun k : ℕ => ((k : ℝ)+1) * ‖t k‖ ^ 2)
    (B : Factor (p n t s)) (hc : ∀ k, Continuous (earning γ B k)) :
    HasSum (fun k => ∫ x, earning γ B k x ∂μ) (∫ x, ∑' k, earning γ B k x ∂μ) := by
  obtain ⟨b,hb,hb'⟩ := earning_bound γ hs ht B
  have hi (k) : Integrable (earning γ B k) μ :=
    (hc k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hasSum_integral_of_summable_integral_norm hi ?_
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun k => ?_) (hb.mul_left (μ.real Set.univ))
  simpa using integral_mono (hi k).norm (integrable_const (b k)) (hb' k)

theorem disk_const (w : ℂ) : Disk (ContinuousMap.const (Fin n → Circle) w) := by
  have h : ev (MvPolynomial.C w : MvPolynomial (Fin n) ℂ) =
      ContinuousMap.const (Fin n → Circle) w := by
    ext1 x
    change MvPolynomial.eval _ (MvPolynomial.C w) = w
    rw [eval_C]
  rw [← h]
  exact disk_poly _

/-- Integrating the analytic trials bounds the score, without a marginal regularity input. -/
theorem score_estimate (ν : Measure Circle) [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1)
    (hn : 0 < n) (ht : Summable fun k : ℕ => ((k : ℝ)+1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (B : Factor (p n t s)) {f H : Boundary n}
    (h : Graph f (f * H)) (he : ∀ x, H x = slope γ B x) :
    (∫ x, -score γ (V' t) (p n t) (p' n t) s x / 2 -
      γ * ∑' k, ‖radialMode t s k‖ ^ 2 ∂law ν γ f) ≤ 0 := by
  let := law_finite ν hγ.le f
  choose u hu hv using fun k i => disk_ratio B k (i : Fin n)
  have htst (k) := integral_test ν hγ.le B f k (hv k)
  have hbound := h.bound ν hγ hg (u := fun k => f * ContinuousMap.const _ (radialMode t s k))
    (v := fun k i => f * u k i)
    (fun k => h.disk.mul (disk_const _)) (fun k i => h.disk.mul (hu k i))
  simp_rw [fun k => (htst k).2, dot_right ν hγ.le] at hbound
  have lim := integrated_limit (law ν γ f) γ hs ht B (fun k => (htst k).1)
  have hle := le_of_tendsto lim.tendsto_sum_nat (Eventually.of_forall hbound)
  simp_rw [fun x => (earning_sum γ hn hs ht B x).tsum_eq, ← he] at hle
  have hi : Integrable (fun x => (H x).re) (law ν γ f) := H.continuous.re.integrable_of_hasCompactSupport
    (μ := law ν γ f) (HasCompactSupport.of_compactSpace _)
  by_cases hI : Integrable (fun x => -score γ (V' t) (p n t) (p' n t) s x / 2 -
      γ * ∑' k, ‖radialMode t s k‖ ^ 2) (law ν γ f)
  · rw [integral_add hi hI] at hle
    exact (add_le_iff_nonpos_right _).mp hle
  · exact (integral_undef hI).le


end Thermal.Angle
