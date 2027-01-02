/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountIdentity

@[expose] public section

/-!
# The alignment of a labelled sector with two blocks

The alignment is a measure-preserving bijection on the ambient
spaces. Restricting to the sector is a separate operation.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle}

/-- Rearrange a full configuration according to the sector's labels. -/
def align (h : n = k + l) (s : Label n k) :
    (Fin n → Circle) ≃ᵐ (Fin k → Circle) × (Fin l → Circle) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Circle) (labelOrder h s)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => Circle))

theorem align_preserving (ν : Measure Circle) [SigmaFinite ν] (h : n = k + l) (s : Label n k) :
    MeasurePreserving (align h s) (Measure.pi fun _ => ν)
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) :=
  (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin l => Circle) (fun _ => ν)).comp
    (MeasurePreserving.symm _ (measurePreserving_piCongrLeft
      (α := fun _ => Circle) (fun _ => ν) (labelOrder h s)))

theorem align_coordinates (h : n = k + l) (s : Label n k) (x : Fin n → Circle) :
    (∀ i, (align h s x).1 i = x (labelOrder h s (Sum.inl i))) ∧
    (∀ i, (align h s x).2 i = x (labelOrder h s (Sum.inr i))) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => Circle) (labelOrder h s)
  have he (j) : e.symm x j = x (labelOrder h s j) := by
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (labelOrder h s)
      (β := fun _ => Circle) (e.symm x) j
    change e (e.symm x) (labelOrder h s j) = _ at hh
    rwa [e.apply_symm_apply, eq_comm] at hh
  exact ⟨fun _ => he _, fun _ => he _⟩
end Thermal.Stability.Rate
