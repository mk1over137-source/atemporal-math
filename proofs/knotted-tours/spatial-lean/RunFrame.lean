/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CameraClear
import RunHeadline

/-! # One simultaneous choice of projection for a straight embedding -/
open PlaneNull TourObservable LatticeLimit
namespace StraightTour

/-- Choose a common regular projection before drawing the uniform tour.
The same positive constants work for all sizes and vertex configurations. -/
theorem projected_headline :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ x : Fin n → Point, GeneralPosition x →
      ∃ a b t, let y := view t (depth a b ∘ x)
               Regular y ∧ Bounds c C n (tourLaw arrows y) := by
  obtain ⟨c,C,hc,hC,h⟩ := headline
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn x hg
  obtain ⟨a,b,t,hr⟩ := clear_exists hg
  exact ⟨a,b,t,hr,(h n hn).1 _ hr.space hr.projected⟩

end StraightTour
