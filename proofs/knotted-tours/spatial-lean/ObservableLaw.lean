/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import ObservableRegular
import GaussProposition

/-! # Laws of random straight-edge tours

The canonical measurable representative, the actual two-arrow diagram
sum, and any normalized Conway system admitting these diagrams all give
the same random variable almost everywhere. Exchangeability transfers
uniform deterministic estimates with unchanged constants.
-/

open PlaneNull EightTrials Equiv CassonGauss LatticeLimit MeasureTheory

namespace TourObservable

noncomputable section

variable {n : ℕ} {ν : ProbabilityMeasure Point}

/-- Distribution of the based signed count on the closed polygon
with independent vertices in their sample order. -/
def law (n : ℕ) (ν : ProbabilityMeasure Point) : ProbabilityMeasure ℤ :=
  (vertexLaw (Fin n) ν).map arrows

/-- The permutation mixture at a regular projection is exactly the finite
law of the based arrow sums, with no loss at repeated edge indices. -/
theorem tour_eq {x : Fin n → Point} (hp : Projected x) :
    tourLaw arrows x = finiteLaw (gauss (straight x)) :=
  congrArg finiteLaw (funext (reorder hp))

theorem gauss_ae (h : PlanesNull (ν : Measure Point)) (ω : Perm (Fin n)) :
    (fun x => arrows (x ∘ ω)) =ᵐ[(vertexLaw (Fin n) ν : Measure (Fin n → Point))]
      fun x => gauss (straight x) ω :=
  (h.ae_projected n).mono fun _ hp => reorder hp ω

/-- The original function with existentially chosen crossing coordinates
is measurable in the completion, and has the stated law. -/
theorem gauss_law (h : PlanesNull (ν : Measure Point)) (n : ℕ) :
    AEMeasurable (fun x => gauss (straight x) 1)
      (vertexLaw (Fin n) ν : Measure (Fin n → Point)) ∧
    (vertexLaw (Fin n) ν).map (fun x => gauss (straight x) 1) = law n ν := by
  have he : arrows =ᵐ[(vertexLaw (Fin n) ν : Measure (Fin n → Point))]
      fun x => gauss (straight x) 1 := gauss_ae h 1
  have hm := measurable_arrows.aemeasurable.congr he
  refine ⟨hm,ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [law,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
  exact Measure.map_congr he.symm

/-- No assumption of a measurable polynomial-valued function on all
formal diagrams is required for the coefficient. -/
theorem coefficient_ae (h : PlanesNull (ν : Measure Point))
    {S : List (GaussFormula.Arrow (GaussFormula.TourTime n)) → Prop}
    {K : List (GaussFormula.Arrow (GaussFormula.TourTime n)) → Polynomial ℤ}
    {L : GaussFormula.Arrow (GaussFormula.TourTime n) →
      List (GaussFormula.Arrow (GaussFormula.TourTime n)) → Polynomial ℤ}
    (hc : GaussFormula.Conway S K L)
    (hs : ∀ x, Regular x → S (GaussFormula.diagram (straight x) 1)) :
    (fun x => (K (GaussFormula.diagram (straight x) 1)).coeff 2)
      =ᵐ[(vertexLaw (Fin n) ν : Measure (Fin n → Point))] arrows := by
  exact (ae_regular h n).mono fun x hr =>
    (GaussFormula.tour_coeff hc _ _ (hs x hr)).trans (reorder hr.projected 1).symm

/-- The geometry itself implies the signed trial bound on almost every
vertex list, simultaneously for all the paired blocks of a uniform tour. -/
theorem trials_ae (h : PlanesNull (ν : Measure Point)) (n : ℕ) :
    ∀ᵐ x ∂(vertexLaw (Fin n) ν : Measure (Fin n → Point)),
      FiniteAtoms.Trials (EightTrials.count (fun e => decide (exchange (oriented x) e ≠ 0)))
        (n/8) FiniteAtoms.rate := by
  apply (ae_regular h n).mono
  intro x hr
  obtain ⟨_,_,_,hd,hs,_⟩ := euclidean x hr.projected.distinct hr.projected.noncollinear hr.space
  exact signed_trials hd hs

private theorem tour_ae (h : PlanesNull (ν : Measure Point)) {P : ProbabilityMeasure ℤ → Prop}
    (hp : ∀ x : Fin n → Point, Regular x → P (finiteLaw (gauss (straight x)))) :
    ∀ᵐ x ∂(vertexLaw (Fin n) ν : Measure (Fin n → Point)), P (tourLaw arrows x) :=
  (ae_regular h n).mono fun x hr => (tour_eq hr.projected).symm ▸ hp x hr

variable {T a c C K : ℝ}

theorem law_decay (h : PlanesNull (ν : Measure Point))
    (hd : ∀ x : Fin n → Point, Regular x →
      Decay (finiteLaw (gauss (straight x))) T a c C) :
    Decay (law n ν) T a c C :=
  (vertexLaw.exchangeable ν).decay measurable_arrows
    (tour_ae (P := fun μ => Decay μ T a c C) h hd)

theorem law_high (h : PlanesNull (ν : Measure Point))
    (hh : ∀ x : Fin n → Point, Regular x → High (finiteLaw (gauss (straight x))) T K) :
    High (law n ν) T K :=
  (vertexLaw.exchangeable ν).high measurable_arrows
    (tour_ae (P := fun μ => High μ T K) h hh)

theorem law_smoothed (h : PlanesNull (ν : Measure Point))
    (hh : ∀ x : Fin n → Point, Regular x → Smoothed (finiteLaw (gauss (straight x))) T c C) :
    Smoothed (law n ν) T c C :=
  (vertexLaw.exchangeable ν).smoothed measurable_arrows
    (tour_ae (P := fun μ => Smoothed μ T c C) h hh)

theorem law_atom_le (h : PlanesNull (ν : Measure Point)) {k : ℤ}
    (hh : ∀ x : Fin n → Point, Regular x →
      T * atom (finiteLaw (gauss (straight x))) k ≤ C) :
    T * atom (law n ν) k ≤ C :=
  (vertexLaw.exchangeable ν).atom_le measurable_arrows
    (tour_ae (P := fun μ => T * atom μ k ≤ C) h hh)

theorem le_law_atom (h : PlanesNull (ν : Measure Point)) {k : ℤ}
    (hh : ∀ x : Fin n → Point, Regular x →
      C ≤ T * atom (finiteLaw (gauss (straight x))) k) :
    C ≤ T * atom (law n ν) k :=
  (vertexLaw.exchangeable ν).le_atom measurable_arrows
    (tour_ae (P := fun μ => C ≤ T * atom μ k) h hh)

end
end TourObservable
