/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import ObservableView

/-! # Measurable choice of a single projection for all tours

Search a countable dense family of frames for the first clear view.
Admit the original view first, so a sample with that property stays fixed.
If there is no clear view, use the original coordinates as a fallback.
The choice does not depend on the order of the vertices.
-/

open PlaneNull TopologicalSpace

namespace TourObservable

noncomputable section

variable {n : ℕ} {x : Fin n → Point}

/-- Shear parameters for the spatial projection. -/
abbrev Parameters := Fin 3 → ℝ

/-- Apply a shear frame simultaneously to every vertex. -/
def view (t : Parameters) (x : Fin n → Point) : Fin n → Point :=
  (LinkParity.Frame.mk (t 0) (t 1) (t 2)).apply ∘ x

theorem view_zero (x : Fin n → Point) : view 0 x = x := by
  funext i
  ext j
  fin_cases j <;> simp [view,LinkParity.Frame.apply]

theorem view_continuous :
    Continuous (fun p : Parameters × (Fin n → Point) => view p.1 p.2) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases j <;> simp <;> fun_prop

theorem view_generalPosition (hg : GeneralPosition x) (t : Parameters) :
    GeneralPosition (view t x) := by
  let F := LinkParity.Frame.mk (t 0) (t 1) (t 2)
  let L : Point →ₗ[ℝ] Point := {
    toFun := F.apply
    map_add' := by
      intro p q
      ext i
      fin_cases i <;> simp [LinkParity.Frame.apply] <;> ring
    map_smul' := by
      intro c p
      ext i
      fin_cases i <;> simp [LinkParity.Frame.apply] <;> ring }
  intro k hk e he
  exact (hg k hk e he).map' L.toAffineMap F.injective

/-- Existence of any view satisfying the projection tests. -/
def Viewable (x : Fin n → Point) : Prop := ∃ t, Clear (view t x)

private def cameras : ℕ → Parameters
  | 0 => 0
  | k + 1 => denseSeq Parameters k

private theorem viewable_iff (x : Fin n → Point) :
    Viewable x ↔ ∃ i, Clear (view (cameras i) x) := by
  refine ⟨fun hx => ?_,fun ⟨i,h⟩ => ⟨_,h⟩⟩
  have hc : Continuous (fun t => view t x) :=
    view_continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq Parameters).exists_mem_open
    (clear_open.preimage hc) hx
  exact ⟨i+1,hi⟩

theorem viewable_open : IsOpen {x : Fin n → Point | Viewable x} := by
  simp_rw [viewable_iff, Set.ofPred_exists]
  exact isOpen_iUnion fun i => clear_open.preimage
    (show Continuous (fun x : Fin n → Point => view (cameras i) x) from
      view_continuous.comp (continuous_const.prodMk continuous_id))

private theorem search (x : Fin n → Point) :
    ∃ i, Clear (view (cameras i) x) ∨ ¬ Viewable x := by
  by_cases h : Viewable x
  · obtain ⟨i,hi⟩ := (viewable_iff x).mp h
    exact ⟨i,Or.inl hi⟩
  exact ⟨0,Or.inr h⟩

open scoped Classical

/-- A total projection choice. The result is an actual triple of real
parameters, with zero the distinguished unmodified projection. -/
def camera (x : Fin n → Point) : Parameters := cameras (Nat.find (search x))

theorem measurable_camera : Measurable (camera (n := n)) := by
  apply (measurable_of_countable cameras).comp
  apply measurable_find (search (n := n))
  intro i
  rw [Set.ofPred_or]
  have hc : Continuous (fun x : Fin n → Point => view (cameras i) x) :=
    view_continuous.comp (continuous_const.prodMk continuous_id)
  exact (clear_open.preimage hc).measurableSet.union viewable_open.measurableSet.compl

theorem camera_clear (h : Viewable x) : Clear (view (camera x) x) :=
  (Nat.find_spec (search x)).resolve_right (not_not.mpr h)

theorem camera_zero (h : Clear x) : camera x = 0 := by
  have he : Nat.find (search x) = 0 := (Nat.find_eq_zero _).mpr
    (Or.inl (by rw [show cameras 0 = 0 from rfl,view_zero]; exact h))
  rw [camera,he]
  rfl

theorem camera_relabel (x : Fin n → Point) (ω : Equiv.Perm (Fin n)) :
    camera (x ∘ ω) = camera x := by
  have e (t : Parameters) : Clear (view t (x ∘ ω)) ↔ Clear (view t x) :=
    relabel_iff (view t x) ω
  have h : Viewable (x ∘ ω) ↔ Viewable x := exists_congr e
  exact congrArg cameras (Nat.find_congr' (hp := search (x ∘ ω)) (hq := search x)
    (fun {k} => or_congr (e (cameras k)) (not_congr h)))

end
end TourObservable
