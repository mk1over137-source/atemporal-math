/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import RunBridge
import RunMassLower

/-! # Matching bounds on the largest atom for straight tours -/

open PlaneNull TourObservable LatticeLimit MeasureTheory
namespace StraightTour
noncomputable section

/-- The interval contains the largest integer atom of the indicated law. -/
def Bounds (c C : ℝ) (n : ℕ) (μ : ProbabilityMeasure ℤ) : Prop :=
  c / (n:ℝ)^2 ≤ largest μ ∧ largest μ ≤ C / (n:ℝ)^2

/-- Uniform constants for all regular deterministic projections and all
independent common vertex laws giving planes measure zero. -/
theorem headline :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      (∀ x : Fin n → Point, GeneralPosition x → Projected x →
        Bounds c C n (tourLaw arrows x)) ∧
      (∀ ν : ProbabilityMeasure Point, PlanesNull (ν : Measure Point) →
        Bounds c C n (law n ν)) := by
  obtain ⟨B,hB,h⟩ := second_moment
  obtain ⟨c,hc,hl⟩ := lower hB h
  obtain ⟨C,hC,hu⟩ := SharpTour.upper
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := hl n hn
  exact ⟨fun x hg hp => ⟨h₁ x,largest_upper hu hn hg hp⟩,
    fun ν hp => ⟨h₂ ν,ciSup_le (SharpTour.atom_upper hu hn hp)⟩⟩

/-- A normalized Conway system on the projected diagrams inherits both
bounds with the same constants. This is a restatement for formal systems.
`StraightConway.straight_headline` states the bounds for an invariant. -/
theorem coefficients :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ x : Fin n → Point,
      GeneralPosition x → Projected x →
      ∀ {S : List (GaussFormula.Arrow (GaussFormula.TourTime n)) → Prop}
        {K : List (GaussFormula.Arrow (GaussFormula.TourTime n)) → Polynomial ℤ}
        {L : GaussFormula.Arrow (GaussFormula.TourTime n) →
          List (GaussFormula.Arrow (GaussFormula.TourTime n)) → Polynomial ℤ},
      GaussFormula.Conway S K L → (∀ ω, S (GaussFormula.diagram (EightTrials.straight x) ω)) →
      Bounds c C n (finiteLaw (fun ω =>
        (K (GaussFormula.diagram (EightTrials.straight x) ω)).coeff 2)) := by
  obtain ⟨c,C,hc,hC,h⟩ := headline
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn x hg hp S K L hK hS
  rw [coefficient_law hp hK hS]
  exact (h n hn).1 x hg hp

end
end StraightTour
