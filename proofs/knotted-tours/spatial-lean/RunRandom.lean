/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import RunHeadline
import GaussRealization

/-! # Two-sided coefficient estimates for plane-null random polygons -/
open PlaneNull TourObservable LatticeLimit MeasureTheory EightTrials GaussFormula
namespace StraightTour
noncomputable section

variable {n : ℕ} {ν : ProbabilityMeasure Point}
  {S : List (Arrow (TourTime n)) → Prop}
  {K : List (Arrow (TourTime n)) → Polynomial ℤ}
  {L : Arrow (TourTime n) → List (Arrow (TourTime n)) → Polynomial ℤ}

theorem random_law (h : PlanesNull (ν : Measure Point)) (hc : Conway S K L)
    (hs : ∀ x, Regular x → S (diagram (straight x) 1)) :
    (vertexLaw (Fin n) ν).map (fun x => (K (diagram (straight x) 1)).coeff 2) =
      law n ν := by
  have he := coefficient_ae h hc hs
  have hm := measurable_arrows.aemeasurable.congr he.symm
  apply ProbabilityMeasure.toMeasure_injective
  rw [law,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
  exact Measure.map_congr he

/-- Both sides hold for every polynomial system admitting the regular
diagrams. Its coefficient only needs to be measurable almost everywhere. -/
theorem random_coefficients :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ ν : ProbabilityMeasure Point, PlanesNull (ν : Measure Point) →
      ∀ {S : List (Arrow (TourTime n)) → Prop}
        {K : List (Arrow (TourTime n)) → Polynomial ℤ}
        {L : Arrow (TourTime n) → List (Arrow (TourTime n)) → Polynomial ℤ},
        Conway S K L → (∀ x, Regular x → S (diagram (straight x) 1)) →
        Bounds c C n ((vertexLaw (Fin n) ν).map
          (fun x => (K (diagram (straight x) 1)).coeff 2)) := by
  obtain ⟨c,C,hc,hC,h⟩ := headline
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn ν hν S K L hK hS
  rw [random_law hν hK hS]
  exact (h n hn).2 ν hν

end
end StraightTour
