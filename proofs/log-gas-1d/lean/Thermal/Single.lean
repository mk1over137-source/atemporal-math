/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import LogGas.Line
import Thermal.FreeEnergy

/-!
# One particle at every inverse temperature

Apply the existing unconditional static results of the LogGas library,
developed with Claude. For one particle the joint entropy equals the one-body
entropy and the interaction sum is empty. No operator realisation is needed.
-/

open MeasureTheory Real Set

namespace Thermal

private theorem single_law {ν : Measure ℝ} {ρ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ρ x)
    (h1 : (∫ x, ρ x ∂ν) = 1) :
    ∃ P : Measure (Fin 1 → ℝ), IsProbabilityMeasure P ∧
      (∑ i, P.map (fun x => x i)) = ν.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  let μ := ν.withDensity fun x => ENNReal.ofReal (ρ x)
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1, ENNReal.ofReal_one]
  let j (x : ℝ) (_ : Fin 1) := x
  have hj : Measurable j := Measurable.of_eval (fun _ => measurable_id)
  refine ⟨μ.map j, (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).mpr hμ, ?_⟩
  simp only [Measure.map_map (measurable_pi_apply _) hj]
  simp [Function.comp_def, j, μ]

private theorem single_free_energy {S D γ : ℝ} (hγ : 0 ≤ γ) (h : D ≤ S + log (2 * π)) :
    γ * D + (1 - γ) * S - dysonCost 1 γ ≤ S := by
  have hn := (Gamma_pos_of_pos (show 0 < 1 + γ by linarith)).ne'
  have hc : dysonCost 1 γ = γ * log (2 * π) := by
    simp [dysonCost, angleCost, div_self hn]
  rw [hc]
  linarith [mul_le_mul_of_nonneg_left h hγ]

/-- The full line inequality at one particle, with no flow hypotheses. -/
theorem single_line {γ : ℝ} (hγ : 0 ≤ γ) {ρ : ℝ → ℝ} (hm : Measurable ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∫ x, ρ x = 1)
    (hmom : Integrable fun x => ρ x * log (1 + |x|))
    (hent : Integrable fun x => ρ x * log⁺ (ρ x)) :
    γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x)) -
      dysonCost 1 γ ≤ ∫ x, ρ x * log (ρ x) := by
  obtain ⟨P, hP, hs⟩ := single_law h0 h1
  have h := (LogGas.theoremL_line (N := 1) (by decide) hm h0 (by simpa using h1)
    hmom hent P hs (ae_of_all _ fun _ _ _ hij => (hij (Subsingleton.elim _ _)).elim) (by simp)).2.2
  apply single_free_energy hγ
  simp at h ⊢
  linarith

/-- The full circle inequality at one particle, with no flow hypotheses. -/
theorem single_circle {γ : ℝ} (hγ : 0 ≤ γ) {ρ : ℝ → ℝ} (hm : Measurable ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∫ x in (0 : ℝ)..2 * π, ρ x = 1)
    (hent : IntegrableOn (fun x => ρ x * log⁺ (ρ x)) (Ioc 0 (2 * π))) :
    γ * (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
      ρ x * ρ y * -log |2 * sin ((x - y) / 2)|) +
      (1 - γ) * (∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x)) - dysonCost 1 γ ≤
      ∫ x in (0 : ℝ)..2 * π, ρ x * log (ρ x) := by
  have hμ := h1
  rw [intervalIntegral.integral_of_le two_pi_pos.le] at hμ
  obtain ⟨P, hP, hs⟩ := single_law h0 hμ
  have h := (LogGas.theoremL_circle (N := 1) (by decide) hm h0 (by simpa using h1)
    hent P hs (ae_of_all _ fun _ _ _ hij => (hij (Subsingleton.elim _ _)).elim) (by simp)).2.2
  apply single_free_energy hγ
  simp at h ⊢
  linarith

end Thermal
