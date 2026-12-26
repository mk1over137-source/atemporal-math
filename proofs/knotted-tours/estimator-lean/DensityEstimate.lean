/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import EstimatorTail
import EmpiricalMean

/-! # Expected uniform error of the cutoff estimator -/

open MeasureTheory Filter Set LatticeLimit
open scoped Real
namespace DensityEstimate
noncomputable section

variable {N : ℕ} {B : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

private theorem discrepancy_mean (hN : 0 < N) (s : ℝ) :
    (∫ w : Fin N → ℝ, discrepancy μ w s ∂Measure.pi (fun _ => μ)) ≤ 1 / Real.sqrt N := by
  simp only [discrepancy,emp,charFun_apply_real]
  exact empirical_bound μ hN (wave s) (by unfold wave; fun_prop) (fun x => (wave_norm s x).le)

theorem expected_discrepancy (hN : 0 < N) (hB : 0 ≤ B) :
    (∫ w : Fin N → ℝ, ∫ s in Icc (-B) B, discrepancy μ w s ∂volume
      ∂Measure.pi (fun _ => μ)) ≤ 2*B / Real.sqrt N := by
  have hi := discrepancy_integrable (N := N) μ B
  rw [integral_integral_swap hi]
  refine (integral_mono hi.integral_prod_right (integrable_const (1 / Real.sqrt N))
    (discrepancy_mean μ hN)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
  ring

/-- No discretization of x is needed. The supremum is integrable with
respect to the full product law on the N observations. -/
theorem bias_sampling (hN : 0 < N) (hB : 0 ≤ B) {R : ℝ} {f : ℝ → ℂ}
    (h : ∀ x, ‖cut B (fun s => charFun μ (2*π*s)) x - f x‖ ≤ R) :
    Integrable (supError B f) (Measure.pi (fun _ : Fin N => μ)) ∧
    (∫ w : Fin N → ℝ, supError B f w ∂Measure.pi (fun _ => μ)) ≤
      2*B / Real.sqrt N + R := by
  have hi := integrable_supError (N := N) μ h
  refine ⟨hi,?_⟩
  have hd := (discrepancy_integrable (N := N) μ B).integral_prod_left
  apply (integral_mono hi (hd.add (integrable_const R)) (fun w => (uniform_error μ h w).2)).trans
  simp only [Pi.add_apply]
  rw [integral_add hd (integrable_const R),integral_const,probReal_univ,one_smul]
  exact add_le_add_left (expected_discrepancy μ hN hB) _

private theorem cut_diff {A : ℝ} {ν : ProbabilityMeasure ℝ} (hB : 0 ≤ B)
    (h : ∀ s ∈ Icc (-B) B, ‖charFun μ (2*π*s) - cyclicChar ν s‖ ≤ A) (x : ℝ) :
    ‖cut B (fun s => charFun μ (2*π*s)) x - cut B (cyclicChar ν) x‖ ≤ 2 * B * A := by
  have h₁ : Continuous (charFun μ) := continuous_charFun
  have h₂ : Continuous (charFun (ν : Measure ℝ)) := continuous_charFun
  refine (cut_bound (show Continuous (fun s => charFun μ (2*π*s)) by fun_prop)
    (show Continuous (cyclicChar ν) by unfold cyclicChar; fun_prop) B x).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const A) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using h s hs
  · rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
    ring


variable {ν : ProbabilityMeasure ℝ} {C c : ℝ}

/-- A uniform error A in the characteristic function on the observed band
costs 2BA. The remaining term is the Fourier tail of the target law. -/
theorem cutoff_bias {A : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ s, ‖cyclicChar ν s‖ ≤ C * Real.exp (-c * |s| ^ (1/6:ℝ)))
    (ha : ∀ s ∈ Icc (-B) B, ‖charFun μ (2*π*s) - cyclicChar ν s‖ ≤ A) (x : ℝ) :
    ‖cut B (fun s => charFun μ (2*π*s)) x - (density ν x : ℂ)‖ ≤
      2 * B * A + tailCost C c * Real.exp (-(c/2)*B^(1/6:ℝ)) :=
  (norm_sub_le_norm_sub_add_norm_sub _ (cut B (cyclicChar ν) x) _).trans
    (add_le_add (cut_diff μ hB ha x) (cutoff_error hc hC hB h x))

/-- Expected uniform error from two bias coefficients, the sample size
and the decay of the target law. -/
theorem cutoff_sampling {a b : ℝ} (hN : 0 < N) (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ s, ‖cyclicChar ν s‖ ≤ C * Real.exp (-c * |s| ^ (1/6:ℝ)))
    (ha : ∀ s ∈ Icc (-B) B, ‖charFun μ (2*π*s) - cyclicChar ν s‖ ≤ a*B^2 + b*B^4) :
    Integrable (supError B (fun x => (density ν x : ℂ))) (Measure.pi (fun _ : Fin N => μ)) ∧
    (∫ w : Fin N → ℝ, supError B (fun x => (density ν x : ℂ)) w ∂Measure.pi (fun _ => μ)) ≤
      2*a*B^3 + 2*b*B^5 + 2*B/Real.sqrt N + tailCost C c * Real.exp (-(c/2)*B^(1/6:ℝ)) := by
  obtain ⟨hi,he⟩ := bias_sampling μ hN hB (cutoff_bias μ hB hc hC h ha)
  exact ⟨hi,he.trans_eq (by ring)⟩
end
end DensityEstimate
