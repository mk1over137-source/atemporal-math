/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCountIntegral

@[expose] public section

/-!
# A fixed ordering of labels inside each sector

Order labels by any fixed bijection on each side. This never uses
an ordering of positions on the circle.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {n k l : ℕ} {I : Set Circle}

/-- A bijection that places the labels in the sector first. -/
def labelOrder (h : n = k + l) (s : Label n k) : Fin k ⊕ Fin l ≃ Fin n :=
  let p : Fin n → Prop := fun i => i ∈ s.val
  letI : DecidablePred p := fun i => inferInstanceAs (Decidable (i ∈ s.val))
  have h₁ : Fintype.card {i // p i} = k :=
    (Fintype.card_coe s.val).trans (label_size s)
  have h₂ : Fintype.card {i // ¬ p i} = l := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, h₁]
    omega
  (Equiv.sumCongr (Fintype.equivFinOfCardEq h₁).symm
    (Fintype.equivFinOfCardEq h₂).symm).trans (Equiv.sumCompl p)

theorem labelOrder_inl (h : n = k + l) (s : Label n k) (i : Fin k) :
    labelOrder h s (Sum.inl i) ∈ s.val := by
  unfold labelOrder
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  exact Subtype.property _

theorem labelOrder_inr (h : n = k + l) (s : Label n k) (i : Fin l) :
    labelOrder h s (Sum.inr i) ∉ s.val := by
  unfold labelOrder
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
  exact Subtype.property (p := fun j => j ∉ s.val) _
end Thermal.Stability.Rate
