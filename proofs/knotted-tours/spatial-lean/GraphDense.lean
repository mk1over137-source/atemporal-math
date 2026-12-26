/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import PlaneNull
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # General position in arbitrary open sets of vertex lists -/

open PlaneNull MeasureTheory
namespace StraightTour

/-- Every nonconstant linear level set is a proper affine subspace. -/
theorem planesNull_volume : PlanesNull (volume : Measure Point) := by
  intro f hf b
  let s := AffineSubspace.comap f.toAffineMap ({b} : AffineSubspace ℝ ℝ)
  apply Measure.addHaar_affineSubspace volume s
  intro h
  have hc (x : Point) : f x = b := by
    change x ∈ s
    rw [h]
    exact AffineSubspace.mem_top ℝ Point x
  exact hf (LinearMap.ext fun x => (hc x).trans ((hc 0).symm.trans (map_zero f)))

/-- Any finite vertex list admits arbitrarily close perturbations in general
position. The auxiliary sampling law has exactly the null sets of volume. -/
theorem general_dense (n : ℕ) : Dense {x : Fin n → Point | GeneralPosition x} := by
  let μ := (volume : Measure Point).toFinite
  have : μ.IsOpenPosMeasure := (absolutelyContinuous_toFinite volume).isOpenPosMeasure
  have h : PlanesNull μ := fun f hf b => toFinite_absolutelyContinuous volume
    (planesNull_volume f hf b)
  exact Measure.dense_of_ae (h.ae_generalPosition (Fin n))

end StraightTour
