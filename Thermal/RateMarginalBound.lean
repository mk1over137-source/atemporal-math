/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateProfileMass

@[expose] public section

/-!
# Applying the union bound to one assignment

The singleton uses the outside integral and every other label uses the
inside integral. The argument does not require distinct coordinates.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Set

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ L : ℝ} {a b : ℂ}
  {s : Circle → ℝ} {I : Set Circle}

theorem assigned_integrable (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hm : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (i : Fin n) :
    Integrable (assigned γ s i a b) (Measure.pi fun _ => ν) :=
  Integrable.fintype_prod (f := fun j => tilted γ s (labelled i a b j))
    fun _ => tilted_integrable hγ hg hm hs hi (labelled_inside ha hb _ _)

theorem assigned_miss (hν : ν.real Set.univ = 2 * π) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hm : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hI : MeasurableSet I)
    (h₁ : (∫ z in Iᶜ, tilted γ s a z ∂ν) ≤ L)
    (h₂ : (∫ z in I, tilted γ s b z ∂ν) ≤ L) (i : Fin n) :
    (∫ x in badCount n I, assigned γ s i a b x ∂Measure.pi fun _ => ν) ≤
      n * (L * (1 + ∫ z, s z ∂ν) ^ (n - 1)) := by
  refine miss_integral (I := mismatch I i) (f := fun j => tilted γ s (labelled i a b j))
    (measurable_badCount n hI) (fun _ hx => badCount_witness hx i) (measurable_mismatch hI i)
    (fun _ => tilted_nonneg γ hs (labelled_inside ha hb _ _))
    (fun _ => tilted_integrable hγ hg hm hs hi (labelled_inside ha hb _ _))
    (fun _ => tilted_mass_le hν hγ hg hm hs hi (labelled_inside ha hb _ _)) ?_
  intro j
  by_cases he : j = i
  · simpa [mismatch, labelled, he] using h₁
  · simpa [mismatch, labelled, he] using h₂

end Thermal.Stability.Rate
