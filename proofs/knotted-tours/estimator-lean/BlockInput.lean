/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/


import BlockReplacement

/-! # Conditional block inputs from symmetric perturbations -/

open MeasureTheory Complex
open scoped ProbabilityTheory
namespace DensityEstimate

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z A D : Ω → ℝ} {K : ℝ}

/-- The unperturbed phase, in radians. -/
noncomputable def blockPhase (t z : ℝ) : ℂ := exp (↑(t*z) * I)

private theorem integrable_phase (t : ℝ) (hZ : Measurable Z) :
    Integrable (fun w => blockPhase t (Z w)) μ := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun w =>
    (norm_exp_ofReal_mul_I (t * Z w)).le)
  unfold blockPhase
  exact Measurable.aestronglyMeasurable (by fun_prop)

omit [IsProbabilityMeasure μ] in
private theorem char_map (t : ℝ) (hZ : Measurable Z) :
    charFun (μ.map Z) t = ∫ w, blockPhase t (Z w) ∂μ := by
  rw [charFun_apply_real]
  simp_rw [← Complex.ofReal_mul]
  exact integral_map hZ.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))

omit [IsProbabilityMeasure μ] in
private theorem perturbation_law (r : ℝ)
    (hZ : Measurable Z) (hA : Measurable A) (hD : Measurable D)
    (hs : μ.map (fun w => (Z w, A w, D w)) = μ.map (fun w => (Z w, -A w, D w))) :
    μ.map (fun w => Z w + r*A w + r^2*D w) = μ.map (fun w => Z w - r*A w + r^2*D w) := by
  let F := fun p : ℝ × ℝ × ℝ => p.1 + r*p.2.1 + r^2*p.2.2
  have hm : Measurable F := by unfold F; fun_prop
  have hh := congrArg (Measure.map F) hs
  rw [Measure.map_map hm (by fun_prop), Measure.map_map hm (by fun_prop)] at hh
  simpa only [Function.comp_def, F, mul_neg, sub_eq_add_neg] using hh

private theorem paired_char (t r : ℝ)
    (hZ : Measurable Z) (hA : Measurable A) (hD : Measurable D)
    (hs : μ.map (fun w => (Z w, A w, D w)) = μ.map (fun w => (Z w, -A w, D w))) :
    Integrable (fun w => paired t r (Z w) (A w) (D w)) μ ∧
    charFun (μ.map (fun w => Z w + r*A w + r^2*D w)) t =
      ∫ w, paired t r (Z w) (A w) (D w) ∂μ := by
  have hp : Measurable (fun w => Z w + r*A w + r^2*D w) := by fun_prop
  have hm : Measurable (fun w => Z w - r*A w + r^2*D w) := by fun_prop
  have h₁ := integrable_phase (μ := μ) t hp
  have h₂ := integrable_phase (μ := μ) t hm
  simp_rw [paired_eq]
  refine ⟨(h₁.add h₂).div_const _, ?_⟩
  change _ = ∫ w, (blockPhase t (Z w + r*A w + r^2*D w) +
    blockPhase t (Z w - r*A w + r^2*D w)) / 2 ∂μ
  rw [integral_div, integral_add h₁ h₂, ← char_map t hp, ← char_map t hm,
    perturbation_law r hZ hA hD hs]
  ring

private theorem weighted_integrable (t : ℝ) (hZ : Measurable Z)
    {G : Ω → ℝ} (hG : Measurable G) (h₂ : Integrable (fun w => G w ^ 2) μ) :
    Integrable (fun w => blockPhase t (Z w) * (G w : ℂ)) μ := by
  have hi := ((memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mpr h₂).integrable
    (by norm_num)
  exact hi.ofReal.bdd_mul (integrable_phase t hZ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => (norm_exp_ofReal_mul_I (t * Z w)).le)

private theorem expand_leading (t r z a d : ℝ) :
    leading t r z a d = blockPhase t z -
      (↑(t*r) : ℂ)^2/2 * (blockPhase t z * ↑(a^2)) +
      (↑(t*r^2) * I) * (blockPhase t z * d) := by
  unfold leading blockPhase
  push_cast
  ring

/-- The expected leading polynomial depends only on the three Fourier
moments weighted by one, the squared linear coefficient, and the drift. -/
theorem leading_integral (t r : ℝ) (hZ : Measurable Z) (hA : Measurable A) (hD : Measurable D)
    (ha : Integrable (fun w => A w ^ 4) μ) (hd : Integrable (fun w => D w ^ 2) μ) :
    Integrable (fun w => leading t r (Z w) (A w) (D w)) μ ∧
    (∫ w, leading t r (Z w) (A w) (D w) ∂μ) = charFun (μ.map Z) t -
      (↑(t*r) : ℂ)^2/2 * (∫ w, blockPhase t (Z w) * ↑(A w ^ 2) ∂μ) +
      (↑(t*r^2) * I) * (∫ w, blockPhase t (Z w) * D w ∂μ) := by
  have hs : Integrable (fun w => (A w ^ 2)^2) μ := by simpa only [← pow_mul] using ha
  have h₀ := integrable_phase (μ := μ) t hZ
  have h₁ := (weighted_integrable t hZ (G := fun w => A w ^ 2) (by fun_prop) hs).const_mul
    ((↑(t*r) : ℂ)^2/2)
  have h₂ := (weighted_integrable t hZ hD hd).const_mul (↑(t*r^2) * I)
  simp_rw [expand_leading]
  refine ⟨(h₀.sub h₁).add h₂, ?_⟩
  rw [integral_add (h₀.sub' h₁) h₂, integral_sub h₀ h₁, integral_const_mul,
    integral_const_mul, char_map t hZ]

/-- Joint invariance under flipping the linear coefficient yields a block
for the characteristic function of the actual perturbed variable. -/
theorem block_input (t r : ℝ)
    (hZ : Measurable Z) (hA : Measurable A) (hD : Measurable D)
    (hs : μ.map (fun w => (Z w, A w, D w)) = μ.map (fun w => (Z w, -A w, D w)))
    (ha : Integrable (fun w => A w ^ 4) μ) (hd : Integrable (fun w => D w ^ 2) μ)
    (h₁ : (∫ w, A w ^ 4 ∂μ) ≤ K) (h₂ : (∫ w, D w ^ 2 ∂μ) ≤ K) :
    Block K t r (charFun (μ.map (fun w => Z w + r*A w + r^2*D w)) t)
      (∫ w, leading t r (Z w) (A w) (D w) ∂μ) := by
  obtain ⟨hi, he⟩ := paired_char t r hZ hA hD hs
  exact ⟨Ω, inferInstance, μ, Z, A, D, inferInstance, hi,
    (leading_integral t r hZ hA hD ha hd).1, ha, hd, h₁, h₂, he, rfl⟩

omit [IsProbabilityMeasure μ] in
/-- An almost sure sign reversal by a measure-preserving map suffices
for the required joint symmetry. -/
theorem joint_flip_of_preserving {S : Ω → Ω} (hS : MeasurePreserving S μ μ)
    (hZ : Measurable Z) (hA : Measurable A) (hD : Measurable D)
    (hf : ∀ᵐ w ∂μ, Z (S w) = Z w ∧ A (S w) = -A w ∧ D (S w) = D w) :
    μ.map (fun w => (Z w, A w, D w)) = μ.map (fun w => (Z w, -A w, D w)) := by
  calc
    _ = (μ.map S).map (fun w => (Z w, A w, D w)) := by rw [hS.map_eq]
    _ = _ := by
      rw [Measure.map_map (by fun_prop) hS.measurable]
      apply Measure.map_congr
      filter_upwards [hf] with w hw
      simp only [Function.comp_apply, hw.1, hw.2.1, hw.2.2]

end DensityEstimate
