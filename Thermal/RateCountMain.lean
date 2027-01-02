/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountControl
public import Thermal.RateCountMoment

@[expose] public section

/-!
# Exact intensity on each side of the cut

Separate the two positive measures using their disjoint supports.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle} {ν : Measure Circle} {Q : (Fin n → Circle) → ℝ}

theorem restrict_two {μ ξ : Measure Circle} (hμ : ∀ᵐ x ∂μ, x ∈ I)
    (hξ : ∀ᵐ x ∂ξ, x ∈ Iᶜ) :
    (μ + ξ).restrict I = μ ∧ (μ + ξ).restrict Iᶜ = ξ := by
  have h₁ : μ.restrict Iᶜ = 0 := Measure.restrict_eq_zero.mpr (ae_iff.mp hμ)
  have h₂ : ξ.restrict I = 0 := by
    apply Measure.restrict_eq_zero.mpr
    simpa using ae_iff.mp hξ
  simp only [Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem hμ,
    Measure.restrict_eq_self_of_ae_mem hξ, h₁, h₂, add_zero, zero_add, and_self]

theorem AlignedLaw.intensities [SigmaFinite ν] {h : n = k + l}
    {f : (Fin k → Circle) → ℝ} {g : (Fin l → Circle) → ℝ}
    (a : AlignedLaw ν Q (sorted h I Q) f g) (hI : MeasurableSet I)
    (d : BlockLaw (configBase ν n) Q)
    (hs : ∀ᵐ x ∂configBase ν n, Q x ≠ 0 → x ∈ countSet n k I) :
    (intensity ν Q).restrict I = intensity ν f ∧
      (intensity ν Q).restrict Iᶜ = intensity ν g := by
  have hp := positive_on_law (ν := blocksBase ν k l) a.data.meas
  have hl := coords_support measurable_fst hI
    (hp.mono fun _ hz => (sorted_support h I Q hz.ne').1)
  have hr := coords_support measurable_snd hI.compl
    (hp.mono fun _ hz => (sorted_support h I Q hz.ne').2)
  have he := restrict_two hl hr
  rw [← sorted_total h hI d hs, a.left, a.right] at he
  exact he
end Thermal.Stability.Rate
