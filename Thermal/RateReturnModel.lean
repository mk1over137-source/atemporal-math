/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateFitTransfer

@[expose] public section

/-!
# Composition of event and fit transfers
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Return any measurable event and, for this same event, any fit of its
retained law. P is the source law and Q the comparison law. -/
def returnsFits {m : ℕ} (ν : Measure Circle) (P Q : (Fin (m + 1) → Circle) → ℝ) : Prop :=
  ∀ E : Set (Fin (m + 1) → Circle), MeasurableSet E →
    ∃ A : Set (Fin (m + 1) → Circle), MeasurableSet A ∧
      (∫ x in A, P x ∂configBase ν (m + 1)) = (∫ x in E, Q x ∂configBase ν (m + 1)) ∧
      ∀ (p H : ℝ) (a b : ℂ) (w : Circle → ℝ), ‖a‖ < 1 → ‖b‖ < 1 →
        CircleData ν (retained p E Q) w → pairFit ν m w a b H →
        ∃ (α β : ℂ) (v : Circle → ℝ), ‖α‖ < 1 ∧ ‖β‖ < 1 ∧
          separation α β = separation a b ∧ CircleData ν (retained p A P) v ∧
          pairFit ν m v α β H

variable {ν : Measure Circle} {m : ℕ} {P Q R : (Fin (m + 1) → Circle) → ℝ}

theorem returnsFits.refl (ν : Measure Circle) (P : (Fin (m + 1) → Circle) → ℝ) :
    returnsFits ν P P := by
  intro E he
  exact ⟨E, he, rfl, fun _ _ a b w ha hb d h => ⟨a, b, w, ha, hb, rfl, d, h⟩⟩

theorem returnsFits.trans (h : returnsFits ν P Q) (k : returnsFits ν Q R) :
    returnsFits ν P R := by
  intro E he
  obtain ⟨A, ha, ea, fa⟩ := k E he
  obtain ⟨B, hb, eb, fb⟩ := h A ha
  refine ⟨B, hb, eb.trans ea, ?_⟩
  intro p H a b w hi hj d fit
  obtain ⟨c, e, u, hc, hd, h₁, du, hu⟩ := fa p H a b w hi hj d fit
  obtain ⟨f, g, v, hf, hg, h₂, dv, hv⟩ := fb p H c e u hc hd du hu
  exact ⟨f, g, v, hf, hg, h₂.trans h₁, dv, hv⟩
end Thermal.Stability.Rate
