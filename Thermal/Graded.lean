/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Shift
public import Mathlib.Analysis.InnerProductSpace.Dual

public section

/-!
# Algebraic backward shifts on an orthogonal grading

Apply the Riesz representation theorem only on the preceding homogeneous
block. This constructs the adjoint on the original algebraic domain, even
if the domain itself is incomplete.
-/

open scoped InnerProductSpace

noncomputable section

namespace Thermal

/-- A grading with complete, mutually orthogonal summands. Every vector
is a finite sum of block vectors. -/
structure Grading (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Block of homogeneous degree k. -/
  H : ℕ → Submodule ℝ E
  full : (⨆ k, H k) = ⊤
  complete : ∀ k, CompleteSpace (H k)
  orth : ∀ {k l : ℕ}, k ≠ l → ∀ {x y : E}, x ∈ H k → y ∈ H l → ⟪x, y⟫_ℝ = 0

namespace Grading

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : Grading E)
  (M : E →ₗᵢ[ℝ] E)

/-- Coordinate multiplication increases homogeneous degree by one. -/
@[expose] def Raises : Prop := ∀ k, ∀ x ∈ G.H k, M x ∈ G.H (k + 1)

private theorem pair_blocks {x z : E}
    (h : ∀ k, ∀ y ∈ G.H k, ⟪x, M y⟫_ℝ = ⟪z, y⟫_ℝ) (y : E) :
    ⟪x, M y⟫_ℝ = ⟪z, y⟫_ℝ := by
  have hy : y ∈ ⨆ k, G.H k := by rw [G.full]; exact Submodule.mem_top
  refine Submodule.iSup_induction G.H (motive := fun w => ⟪x, M w⟫_ℝ = ⟪z, w⟫_ℝ) hy ?_ ?_ ?_
  · exact h
  · simp
  · intro a b ha hb
    rw [map_add, inner_add_right, inner_add_right, ha, hb]

private theorem pair_zero (hM : G.Raises M) {x : E} (hx : x ∈ G.H 0) (y : E) :
    ⟪x, M y⟫_ℝ = ⟪(0 : E), y⟫_ℝ := by
  refine G.pair_blocks M ?_ y
  intro k w hw
  rw [inner_zero_left]
  exact G.orth (Nat.zero_ne_add_one k) hx (hM k w hw)

private theorem pair_succ (hM : G.Raises M) {d : ℕ} {x : E} (hx : x ∈ G.H (d + 1)) :
    ∃ z ∈ G.H d, ∀ y, ⟪x, M y⟫_ℝ = ⟪z, y⟫_ℝ := by
  let := G.complete d
  let f := (innerSL ℝ x).comp (M.toContinuousLinearMap.comp (G.H d).subtypeL)
  let z := (InnerProductSpace.toDual ℝ (G.H d)).symm f
  refine ⟨z, z.property, G.pair_blocks M ?_⟩
  intro k w hw
  by_cases hk : d = k
  · subst k
    exact (InnerProductSpace.toDual_symm_apply (x := (⟨w, hw⟩ : G.H d)) (y := f)).symm
  · rw [G.orth (Nat.succ_ne_succ_iff.mpr hk) hx (hM k w hw), G.orth hk z.property hw]

private theorem represents (hM : G.Raises M) (x : E) :
    ∃ z : E, ∀ y, ⟪x, M y⟫_ℝ = ⟪z, y⟫_ℝ := by
  have hx : x ∈ ⨆ k, G.H k := by rw [G.full]; exact Submodule.mem_top
  refine Submodule.iSup_induction G.H
    (motive := fun w => ∃ z : E, ∀ y, ⟪w, M y⟫_ℝ = ⟪z, y⟫_ℝ) hx ?_ ?_ ?_
  · intro d x hx
    cases d with
    | zero => exact ⟨0, G.pair_zero M hM hx⟩
    | succ d =>
      obtain ⟨z, _, hz⟩ := G.pair_succ M hM hx
      exact ⟨z, hz⟩
  · exact ⟨0, by simp⟩
  · intro a b ha hb
    obtain ⟨v, hv⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨v + w, fun y => by rw [inner_add_left, inner_add_left, hv, hw]⟩

/-- The backward shift on the algebraic direct sum, defined using only block adjoints. -/
def backward (hM : G.Raises M) : Module.End ℝ E where
  toFun x := (G.represents M hM x).choose
  map_add' x y := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left, ← (G.represents M hM _).choose_spec, inner_add_left,
      (G.represents M hM x).choose_spec, (G.represents M hM y).choose_spec]
  map_smul' r x := by
    apply ext_inner_right ℝ
    intro v
    rw [RingHom.id_apply, real_inner_smul_left, ← (G.represents M hM _).choose_spec,
      real_inner_smul_left, (G.represents M hM x).choose_spec]

theorem adj (hM : G.Raises M) (x y : E) :
    ⟪x, M y⟫_ℝ = ⟪G.backward M hM x, y⟫_ℝ :=
  (G.represents M hM x).choose_spec y

theorem lowers (hM : G.Raises M) {d : ℕ} {x : E} (hx : x ∈ G.H (d + 1)) :
    G.backward M hM x ∈ G.H d := by
  obtain ⟨z, hz, he⟩ := G.pair_succ M hM hx
  rwa [show G.backward M hM x = z from
    ext_inner_right ℝ fun v => (G.adj M hM x v).symm.trans (he v)]

/-- Each backward shift kills a homogeneous polynomial of degree d after d+1 steps. -/
theorem cutoff (hM : G.Raises M) {d : ℕ} {x : E} (hx : x ∈ G.H d) :
    (G.backward M hM ^ (d + 1)) x = 0 := by
  induction d generalizing x with
  | zero =>
    rw [pow_one]
    exact ext_inner_right ℝ fun v => (G.adj M hM x v).symm.trans (G.pair_zero M hM hx v)
  | succ d ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact ih (G.lowers M hM hx)

end Grading

end Thermal
