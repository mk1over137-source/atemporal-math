/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import GraphBound
import GraphCard

/-! # Cardinality and multiplicity for ambient classes -/
open PlaneNull TourObservable LatticeLimit MeasureTheory
namespace StraightTour
noncomputable section
variable {n : ℕ} [NeZero n]

/-- The ambient class of the unparametrized polygon, retaining no basepoint. -/
def kind (x : Fin n → Point) (ω : Cyclic n) : Quotient ambientSetoid :=
  Quotient.mk _ (polygon x ω.val)

theorem kind_eq (x : Fin n → Point) (ω τ : Cyclic n) :
    kind x ω = kind x τ ↔ Ambient (polygon x ω.val) (polygon x τ.val) :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ ambientSetoid _ _ h⟩

/-- The single-class estimate is stated as a fraction of the (n-1)! cyclic orders. -/
def fraction (x : Fin n → Point) (U : Set Point) : ℝ := by
  classical
  exact ((Finset.univ.filter fun ω : Cyclic n => Ambient (polygon x ω.val) U).card : ℝ) /
    (n - 1).factorial

theorem fraction_le (x : Fin n → Point) {F : Set Point → ℤ} (hf : Invariant F)
    (U : Set Point) : fraction x U ≤ largest (cyclicLaw x F) := by
  classical
  have h : atom (cyclicLaw x F) (F U) ≤ largest (cyclicLaw x F) := by
    apply le_ciSup _ (F U)
    refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    exact measureReal_le_one
  apply le_trans _ h
  rw [fraction,cyclicLaw,finiteLaw.atom_count,cyclic_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  apply Finset.card_le_card
  intro ω hω
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω,hf (Finset.mem_filter.mp hω).2⟩

/-- Bounds for the actual ambient quotient, assuming that the regular
coefficient is represented by an ambient invariant. -/
theorem class_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n →
      ∀ x : Fin n → Point, Embedded x →
      (∃ F, Invariant F ∧ Represented n F) →
      (∀ U, fraction x U ≤ C / (n:ℝ)^2) ∧
      (n:ℝ)^2 ≤ C * (Nat.card (Set.range (kind x)) : ℝ) := by
  obtain ⟨_,C,_,hC,h⟩ := cyclic_headline
  refine ⟨C,hC,?_⟩
  intro n hn h3 x hx hrep
  obtain ⟨F,hf,hd⟩ := hrep
  have hu := (h n h3 x hx F hf hd).2
  exact ⟨fun U => (fraction_le x hf U).trans hu,
    count_of_factors (fun ω : Cyclic n => F (polygon x ω.val)) (kind x)
      (fun ω τ he => hf ((kind_eq x ω τ).mp he)) (by omega : 0 < n) hu⟩

end
end StraightTour
