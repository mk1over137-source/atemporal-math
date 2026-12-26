/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Homogeneous ambient motions on the cones of the two-circle join -/
namespace PetalAmbient

/-- The two circle factors are directions in two real planes. -/
abbrev Plane := ℝ × ℝ

/-- A ray from the origin in this space specifies a point of the three-sphere. -/
abbrev Space := Plane × Plane

/-- The marked directions occur in increasing order of slope. -/
def dir (a : ℕ) : Plane := (1, a)

/-- A full cone over a closed edge between two directions. -/
def edge (a p : ℕ) : Set Space :=
  {z | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ z = (r • dir a, s • dir p)}

/-- Cone on the polygon, before restricting to the sphere. -/
def carrier (E : Set (ℕ × ℕ)) : Set Space :=
  {z | ∃ a p, (a,p) ∈ E ∧ z ∈ edge a p}

/-- The coordinate two-plane cuts out the reference unknot. -/
def standard : Set Space := {z | z.1.1 = 0 ∧ z.2.1 = 0}

/-- A path of homeomorphisms, with joint continuity in both directions. -/
structure Motion where
  /-- Level homeomorphisms. -/
  map : unitInterval → Space ≃ₜ Space
  /-- Continuity in time and space. -/
  cont : Continuous (fun z : unitInterval × Space => map z.1 z.2)
  /-- Joint continuity of the inverses. -/
  invCont : Continuous (fun z : unitInterval × Space => (map z.1).symm z.2)
  /-- Start at the identity. -/
  start : ∀ z, map 0 z = z
  /-- Respect positive rays. -/
  hom : ∀ t (r : ℝ), 0 ≤ r → ∀ z, map t (r • z) = r • map t z

/-- An ambient motion carrying one set onto the other at its endpoint. -/
def Moves (S T : Set Space) : Prop := ∃ H : Motion, H.map 1 '' S = T

end PetalAmbient
