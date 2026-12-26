/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import GraphTransport

/-! # Hamiltonian polygons and ambient transport

Rotating the starting index preserves the polygon itself. A simultaneous
motion of all edges acts on the entire polygon of each fixed tour. -/

namespace StraightTour

open PlaneNull Equiv

variable {n : ℕ} [NeZero n]

/-- The unparametrized straight polygon of a labelled Hamiltonian tour. -/
def polygon (x : Fin n → Point) (ω : Perm (Fin n)) : Set Point :=
  ⋃ i, segment ℝ (x (ω i)) (x (ω (i+1)))

theorem polygon_rotate (x : Fin n → Point) (ω : Perm (Fin n)) (k : Fin n) :
    polygon x ((Equiv.addRight k).trans ω) = polygon x ω := by
  refine Eq.trans ?_ ((Equiv.addRight k).surjective.iUnion_comp
    (fun i => segment ℝ (x (ω i)) (x (ω (i+1)))))
  apply Set.iUnion_congr
  intro i
  change segment ℝ (x (ω (i+k))) (x (ω (i+1+k))) =
    segment ℝ (x (ω (i+k))) (x (ω (i+k+1)))
  rw [add_right_comm i 1 k]

/-- Ambient isotopy on subsets of Euclidean three-space. Joint continuity is
required for the family and its inverse. -/
def Ambient (U V : Set Point) : Prop :=
  ∃ M : unitInterval → Point ≃ₜ Point,
    Continuous (fun p : unitInterval × Point => M p.1 p.2) ∧
    Continuous (fun p : unitInterval × Point => (M p.1).symm p.2) ∧
    (∀ p, M 0 p = p) ∧ M 1 '' U = V

theorem Transport.polygon_ambient {x y : Fin n → Point} (h : Transport x y)
    (ω : Perm (Fin n)) : Ambient (polygon x ω) (polygon y ω) := by
  obtain ⟨M,hf,hb,h₀,_,he⟩ := h
  refine ⟨M,hf,hb,h₀,?_⟩
  rw [polygon,polygon,Set.image_iUnion]
  exact Set.iUnion_congr fun i => he (ω i) (ω (i+1))

variable {U V W : Set Point}

theorem Ambient.refl (U : Set Point) : Ambient U U :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, continuous_snd, fun _ => rfl, Set.image_id U⟩

theorem Ambient.symm (h : Ambient U V) : Ambient V U := by
  obtain ⟨M,hf,hb,h₀,rfl⟩ := h
  exact ⟨fun t => (M t).symm,hb,hf,fun p => (M 0).symm_apply_eq.mpr (h₀ p).symm,
    (M 1).toEquiv.symm_image_image U⟩

theorem Ambient.trans (h : Ambient U V) (k : Ambient V W) : Ambient U W := by
  obtain ⟨f,hf,hb,h₀,rfl⟩ := h
  obtain ⟨g,kg,kb,k₀,rfl⟩ := k
  exact ⟨fun t => (f t).trans (g t),kg.comp (continuous_fst.prodMk hf),
    hb.comp (continuous_fst.prodMk kb),fun p => (congrArg (g 0) (h₀ p)).trans (k₀ p),
    (Set.image_image (g 1) (f 1) U).symm⟩

theorem Ambient.equivalence : Equivalence Ambient :=
  ⟨Ambient.refl, Ambient.symm, Ambient.trans⟩

/-- The setoid for taking the quotient by ambient isotopy of subsets. -/
def ambientSetoid : Setoid (Set Point) := ⟨Ambient,Ambient.equivalence⟩

end StraightTour
