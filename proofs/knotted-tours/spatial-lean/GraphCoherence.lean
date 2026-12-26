/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import GraphClasses

/-! # Exact residual geometric condition for straight polygons -/
open Equiv PlaneNull TourObservable GaussFormula EightTrials
namespace StraightTour
noncomputable section

/-- Agreement of the signed two-arrow sums whenever two regular presentations
have ambient isotopic polygonal images. The two starting points and the
vertex sets need not agree. -/
def Coherent (n : ℕ) [NeZero n] : Prop :=
  ∀ {x y : Fin n → Point}, Regular x → Regular y →
    ∀ σ τ, Ambient (polygon x σ) (polygon y τ) → arrows (x ∘ σ) = arrows (y ∘ τ)

variable {n : ℕ} [NeZero n]

theorem Represented.value {F : Set Point → ℤ} (h : Represented n F)
    {x : Fin n → Point} (hr : Regular x) (σ : Perm (Fin n)) :
    F (polygon x σ) = arrows (x ∘ σ) := by
  obtain ⟨S,K,L,hK,hS,he⟩ := h x hr
  exact (he σ).trans ((conway_coeff_two hK (hS σ)).trans (diagram_value hr.projected σ))

private abbrev Presentation (n : ℕ) :=
  {x : Fin n → Point // Regular x} × Perm (Fin n)

private def index (p : Presentation n) : Quotient ambientSetoid :=
  Quotient.mk _ (polygon p.1.val p.2)

private def score (p : Presentation n) : ℤ := arrows (p.1.val ∘ p.2)

private theorem factors (h : Coherent n) :
    Function.FactorsThrough (score (n := n)) index := by
  intro p q he
  exact h p.1.property q.1.property p.2 q.2 (Quotient.exact he)

/-- This equivalence isolates precisely the geometric statement needed
by the ambient class estimate. The reverse construction only recovers
the second-order polynomial data, with no higher skein information. -/
theorem coherent_iff : Coherent n ↔ ∃ F, Invariant F ∧ Represented n F := by
  constructor
  · intro h
    let f := Function.extend (index (n := n)) score (fun _ => 0)
    refine ⟨fun U => f (Quotient.mk ambientSetoid U),?_,?_⟩
    · intro U V huv
      exact congrArg f (@Quotient.sound _ ambientSetoid U V huv)
    intro x hr
    refine ⟨fun _ => True,quadratic,linearPart,quadratic_system,fun _ => trivial,?_⟩
    intro σ
    rw [quadratic_coeff,diagram_value hr.projected]
    exact congrFun ((factors h).extend_comp (fun _ => 0)) (⟨x,hr⟩,σ)
  rintro ⟨F,hi,hr⟩ x y hx hy σ τ he
  exact (hr.value hx σ).symm.trans ((hi he).trans (hr.value hy τ))

theorem coherent_classes :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n → Coherent n →
      ∀ x : Fin n → Point, Embedded x →
      (∀ U, fraction x U ≤ C / (n:ℝ)^2) ∧
      (n:ℝ)^2 ≤ C * (Nat.card (Set.range (kind x)) : ℝ) := by
  obtain ⟨C,hC,h⟩ := class_bounds
  exact ⟨C,hC,fun n _ hn hg x hx => h n hn x hx (coherent_iff.mp hg)⟩

end
end StraightTour
