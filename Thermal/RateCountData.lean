/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSplitMain

@[expose] public section

/-!
# The finite labels for a count event

A label is a subset of the coordinate indices. Membership of the
positions in a measurable set determines this subset exactly.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- The labels for a count of k among n particles. -/
abbrev Label (n k : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard k)

theorem label_card (n k : ℕ) : Fintype.card (Label n k) = n.choose k := by
  unfold Label
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

variable {n k l : ℕ} {I : Set Circle}

theorem label_size (s : Label n k) : s.val.card = k :=
  (Finset.mem_powersetCard.mp s.property).2

/-- The labels at positions in I for this configuration. -/
def occupants (I : Set Circle) (x : Fin n → Circle) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => x i ∈ I

theorem mem_occupants (I : Set Circle) (x : Fin n → Circle) (i : Fin n) :
    i ∈ occupants I x ↔ x i ∈ I := by
  classical
  simp [occupants]

/-- One labelled sector, with no count ambiguity. -/
def cell (I : Set Circle) (s : Finset (Fin n)) : Set (Fin n → Circle) :=
  {x | occupants I x = s}

/-- All configurations with exactly k labels in I. -/
def countSet (n k : ℕ) (I : Set Circle) : Set (Fin n → Circle) :=
  {x | (occupants I x).card = k}
end Thermal.Stability.Rate
