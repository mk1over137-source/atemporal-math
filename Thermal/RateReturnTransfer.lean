/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateReturnMap

@[expose] public section

/-!
# From a comparison fit to the energy of the original law
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {m : ℕ} {P Q : (Fin (m + 1) → Circle) → ℝ}

theorem returnsFits.apply_retained (h : returnsFits ν P Q)
    {E : Set (Fin (m + 1) → Circle)} {γ c L x H p : ℝ}
    (hE : MeasurableSet E) (he : (∫ y in E, Q y ∂configBase ν (m + 1)) = p)
    (hH : H ≤ 1 / 64)
    (hf : retainedFit ν γ c L (width x) H p (retained p E Q)) :
    ∃ A : Set (Fin (m + 1) → Circle), MeasurableSet A ∧
      (∫ y in A, P y ∂configBase ν (m + 1)) = p ∧ transportedFit ν x (retained p A P) := by
  obtain ⟨A, hA, eA, k⟩ := h E hE
  obtain ⟨a, b, ha, hb, hi, hj, ⟨w, d⟩, hw⟩ := hf
  obtain ⟨α, β, v, hα, hβ, hs, dv, hv⟩ := k p H a b w ha hb d (hw w d).1
  exact ⟨A, hA, eA.trans he, v, H, α, β, a, b, dv, hv, hH, hα, hβ, ha, hb, hi, hj, hs⟩

theorem retained_energy [ν.IsHaarMeasure] {γ : ℝ}
    (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1) (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q : (Fin (m + 1) → Circle) → ℝ) (ρ : Circle → ℝ)
      (E : Set (Fin (m + 1) → Circle)) (x p H c L : ℝ),
      CircleData ν P ρ → (∫ z, ρ z • (z : ℂ) ∂ν) = 0 → deficit ν γ P ρ ≤ T →
      returnsFits ν P Q → MeasurableSet E → (∫ y in E, Q y ∂configBase ν (m + 1)) = p →
      0 ≤ x → 0 ≤ p → 2 * (m + 1 : ℝ) * p ≤ 1 / 8 → H ≤ 1 / 64 →
      retainedFit ν γ c L (width x) H p (retained p E Q) →
      pairing ν ρ ρ ≤ x + C * (1 + p * x) := by
  obtain ⟨C, hC, h⟩ := original_energy hν hm hγ hg T
  refine ⟨C, hC, ?_⟩
  intro P Q ρ E x p H c L d hz hf k hE he hx hp hq hH fit
  obtain ⟨A, hA, eA, ha⟩ := k.apply_retained hE he hH fit
  exact h P ρ A x p d hz hf hA eA hx hp hq ha
end Thermal.Stability.Rate
