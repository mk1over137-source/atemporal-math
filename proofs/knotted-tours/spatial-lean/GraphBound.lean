/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import GraphRegular
import GraphPolygon
import GraphCyclic

/-! # A transfer theorem for cyclic straight tours

The geometric input is isolated from the probability bound. A function on
polygonal images has to be invariant under ambient isotopy and represented
on regular diagrams by the indicated polynomial coefficient.
-/
open Equiv PlaneNull TourObservable LatticeLimit EightTrials GaussFormula
namespace StraightTour
noncomputable section

/-- An integer-valued observable unchanged by ambient motions of three-space. -/
def Invariant (F : Set Point → ℤ) : Prop :=
  ∀ ⦃U V⦄, Ambient U V → F U = F V

variable {n : ℕ} [NeZero n] {F : Set Point → ℤ}

/-- The diagram system may depend on the projected graph, but must work
for every tour in the same projection. -/
def Represented (n : ℕ) [NeZero n] (F : Set Point → ℤ) : Prop :=
  ∀ y : Fin n → Point, Regular y →
    ∃ (S : List (Arrow (TourTime n)) → Prop)
      (K : List (Arrow (TourTime n)) → Polynomial ℤ)
      (L : Arrow (TourTime n) → List (Arrow (TourTime n)) → Polynomial ℤ),
      Conway S K L ∧ (∀ ω, S (diagram (straight y) ω)) ∧
      ∀ ω, F (polygon y ω) = (K (diagram (straight y) ω)).coeff 2

/-- Uniform over cyclic orders, with vertex zero first. -/
def cyclicLaw (x : Fin n → Point) (F : Set Point → ℤ) :=
  finiteLaw (fun ω : Cyclic n => F (polygon x ω.val))

theorem ambient_law {x y : Fin n → Point} (ht : Transport x y) (hr : Regular y)
    (hf : Invariant F) (hd : Represented n F) :
    cyclicLaw x F = tourLaw arrows y := by
  obtain ⟨S,K,L,hK,hS,he⟩ := hd y hr
  have hrot (ω : Perm (Fin n)) (k : Fin n) :
      F (polygon x ((Equiv.addRight k).trans ω)) = F (polygon x ω) := by
    rw [polygon_rotate]
  have e : (fun ω => F (polygon x ω)) = fun ω => (K (diagram (straight y) ω)).coeff 2 :=
    funext fun ω => (hf (ht.polygon_ambient ω)).trans (he ω)
  unfold cyclicLaw
  rw [← cyclic_law (fun ω => F (polygon x ω)) hrot,e]
  exact coefficient_law hr.projected hK hS

/-- Predicates on the observable are the only uninstantiated inputs.
In particular the source vertices may have coplanar quadruples. -/
theorem cyclic_headline :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n →
      ∀ x : Fin n → Point, Embedded x →
      ∀ F : Set Point → ℤ, Invariant F → Represented n F →
        Bounds c C n (cyclicLaw x F) := by
  obtain ⟨c,C,hc,hC,h⟩ := embedded_headline
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn h3 x hx F hf hd
  obtain ⟨y,ht,hr,hb⟩ := h n (by omega) x hx
  rw [ambient_law ht hr hf hd]
  exact hb

end
end StraightTour
