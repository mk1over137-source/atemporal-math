/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import ObservableCamera
import ObservableAtoms

/-! # The projected statistic without a prescribed viewing direction

The measurable selector succeeds whenever a clear frame exists. It is
invariant under reordering, so the same view represents all tours of the
same configuration. Independent plane-null vertices almost surely use
the original projection.
-/

open PlaneNull CassonGauss EightTrials Equiv MeasureTheory LatticeLimit

namespace TourObservable

noncomputable section

variable {n : ℕ} {x : Fin n → Point}

/-- Based two-arrow count in the selected projection. -/
def selected (x : Fin n → Point) : ℤ := arrows (view (camera x) x)

theorem measurable_selected : Measurable (selected (n := n)) :=
  measurable_arrows.comp
    (view_continuous.measurable.comp (measurable_camera.prodMk measurable_id))

theorem selected_reorder (hv : Viewable x) (ω : Perm (Fin n)) :
    selected (x ∘ ω) = gauss (straight (view (camera x) x)) ω := by
  rw [selected,camera_relabel]
  exact reorder (camera_clear hv).1 ω

theorem selected_regular (hv : Viewable x) (hg : GeneralPosition x) :
    Regular (view (camera x) x) :=
  ⟨view_generalPosition hg _,(camera_clear hv).1,(camera_clear hv).2⟩

theorem selected_estimates (hn : 0 < n) (hv : Viewable x) (hg : GeneralPosition x) :
    Estimates (fun ω : Perm (Fin n) => (selected (x ∘ ω) : ℝ)) := by
  have hr := selected_regular hv hg
  simp only [selected_reorder hv]
  exact straight_estimates hn _ hr.projected.distinct hr.projected.noncollinear hr.space

/-- Any exchangeable law concentrated on viewable configurations inherits
the deterministic Fourier estimate for regular projections. -/
theorem selected_decay {μ : ProbabilityMeasure (Fin n → Point)} (he : Exchangeable μ)
    (hv : ∀ᵐ x ∂(μ : Measure (Fin n → Point)), GeneralPosition x ∧ Viewable x)
    {T a c C : ℝ} (hd : ∀ x : Fin n → Point, Regular x →
      Decay (finiteLaw (gauss (straight x))) T a c C) :
    Decay (μ.map selected) T a c C := by
  apply he.decay measurable_selected
  filter_upwards [hv] with x hx
  rw [tourLaw,funext (selected_reorder hx.2)]
  exact hd _ (selected_regular hx.2 hx.1)

variable {ν : ProbabilityMeasure Point}

/-- The projection algorithm does not change the independent plane-null
experiment, even though it is allowed to inspect every vertex. -/
theorem selected_law (h : PlanesNull (ν : Measure Point)) (n : ℕ) :
    (vertexLaw (Fin n) ν).map selected = law n ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [law,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  apply (ae_regular h n).mono
  intro x hx
  rw [selected,camera_zero ⟨hx.projected,hx.separate⟩,view_zero]

end
end TourObservable
