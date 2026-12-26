/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import RunMass
import ObservableLaw

/-! # Uniform lower bound on the largest atom

The centre and radius of the interval are independent of the vertex list.
Consequently a second moment bound for every deterministic tour experiment
also gives the same lower bound on the largest atom after averaging.
-/

open PlaneNull TourObservable MeasureTheory LatticeLimit Equiv
open scoped BigOperators

namespace StraightTour

noncomputable section

variable {n : ℕ} {B : ℝ}

private theorem square_integrable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (v : Ω → ℤ) :
    Integrable (fun k : ℤ => (k:ℝ)^2) (finiteLaw v : Measure ℤ) := by
  let _ : MeasurableSpace Ω := ⊤
  rw [finiteLaw,ProbabilityMeasure.toMeasure_map]
  exact (integrable_map_measure continuous_of_discreteTopology.aestronglyMeasurable
    (measurable_of_countable v).aemeasurable).mpr Integrable.of_finite

/-- At least half the mass in the same interval for every vertex list. -/
theorem Second.tour_window (h : Second B) (hB : 0 < B) (hn : 0 < n) (x : Fin n → Point) :
    1/2 ≤ (tourLaw arrows x : Measure ℤ).real (window (Real.sqrt (2*B)) n) := by
  apply moment_window (μ := tourLaw arrows x) (by positivity) hn (square_integrable _)
  rw [tourLaw,finiteLaw.integral,mul_pow,Real.sq_sqrt (by positivity)]
  have he := h hn x
  rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul] at he
  exact he.trans_eq (by ring)

/-- Exchangeability lets us average this event even when the vertex law is
dependent. There is no common maximizing integer in the hypotheses. -/
theorem Second.exchangeable_window (h : Second B) (hB : 0 < B) (hn : 0 < n)
    {μ : ProbabilityMeasure (Fin n → Point)} (he : Exchangeable μ) :
    1/2 ≤ (μ.map arrows : Measure ℤ).real (window (Real.sqrt (2*B)) n) := by
  have hm (σ : Perm (Fin n)) : Measurable (fun x => arrows (x ∘ σ)) :=
    measurable_arrows.comp (he σ).measurable
  obtain ⟨hi,heq⟩ := mixed.event (μ := μ)
    (D := fun x (σ : Perm (Fin n)) => arrows (x ∘ σ)) hm
    (window (Real.sqrt (2*B)) n)
  rw [he.law measurable_arrows,heq]
  have hu := integral_mono (integrable_const (1/2 : ℝ)) hi (h.tour_window hB hn)
  simpa only [integral_const,probReal_univ,one_smul] using hu

theorem Second.exchangeable_lower (h : Second B) (hB : 0 < B) (hn : 0 < n)
    {μ : ProbabilityMeasure (Fin n → Point)} (he : Exchangeable μ) :
    (1 / (2*(2*Real.sqrt (2*B)+1))) / (n:ℝ)^2 ≤ largest (μ.map arrows) :=
  window_largest (Real.sqrt_nonneg _) hn (h.exchangeable_window hB hn he)

/-- One positive constant for deterministic uniform tours and every
independent common vertex law. This implication uses the moment assumption
on all lists, including degenerate ones. -/
theorem lower (hB : 0 < B) (h : Second B) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      (∀ x : Fin n → Point, c / (n:ℝ)^2 ≤ largest (tourLaw arrows x)) ∧
      (∀ ν : ProbabilityMeasure Point, c / (n:ℝ)^2 ≤ largest (law n ν)) := by
  refine ⟨1 / (2*(2*Real.sqrt (2*B)+1)),by positivity,fun n hn => ⟨?_,?_⟩⟩
  · exact fun x => window_largest (Real.sqrt_nonneg _) hn (h.tour_window hB hn x)
  exact fun ν => h.exchangeable_lower hB hn (vertexLaw.exchangeable ν)

end
end StraightTour
