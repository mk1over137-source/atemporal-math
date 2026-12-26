/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homeomorph.Defs

/-! # The small-displacement step in the exchange lemma

A continuous time-dependent family of displacements, uniformly Lipschitz
in space with constant below one, has a jointly continuous inverse after
addition to the identity. Time may be any topological space.
-/

open scoped NNReal Topology
open Filter

namespace VertexMotion

variable {T E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {K : ℝ≥0} {D : T → E → E}

omit [CompleteSpace E] in
private theorem contraction (hk : K < 1) (hl : ∀ t, LipschitzWith K (D t))
    (t : T) (y : E) : ContractingWith K (fun x => y - D t x) := by
  refine ⟨hk, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
  rw [dist_sub_left]
  exact (hl t).dist_le_mul x z

/-- The inverse is the unique solution of x = y - D(t,x). -/
noncomputable def solve (hk : K < 1) (hl : ∀ t, LipschitzWith K (D t))
    (t : T) (y : E) : E :=
  ContractingWith.fixedPoint _ (contraction hk hl t y)

theorem solve_eq (hk : K < 1) (hl : ∀ t, LipschitzWith K (D t)) (t : T) (y : E) :
    y - D t (solve hk hl t y) = solve hk hl t y :=
  (contraction hk hl t y).fixedPoint_isFixedPt

theorem solve_add (hk : K < 1) (hl : ∀ t, LipschitzWith K (D t)) (t : T) (x : E) :
    solve hk hl t (x + D t x) = x :=
  ((contraction hk hl t _).fixedPoint_unique (x := x) (add_sub_cancel_right x (D t x))).symm

variable [TopologicalSpace T]

theorem continuous_solve (hk : K < 1) (hl : ∀ t, LipschitzWith K (D t))
    (hc : Continuous (fun p : T × E => D p.1 p.2)) :
    Continuous (fun p : T × E => solve hk hl p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let x := solve hk hl p.1 p.2
  let f := fun z : T × E => dist x (z.2 - D z.1 x) / (1 - (K:ℝ))
  have hf : Continuous f := by
    have h₁ : Continuous (fun z : T × E => D z.1 x) :=
      hc.comp (continuous_fst.prodMk continuous_const)
    exact (continuous_const.dist (continuous_snd.sub h₁)).div_const _
  have he : f p = 0 := by
    dsimp [f,x]
    rw [solve_eq, dist_self, zero_div]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ha : ∀ᶠ z in 𝓝 p, f z < ε :=
    hf.continuousAt.eventually_lt continuousAt_const (he.trans_lt hε)
  refine ha.mono fun z hz => ?_
  rw [dist_comm]
  exact lt_of_le_of_lt ((contraction hk hl z.1 z.2).dist_fixedPoint_le x) hz

/-- Adjoining the parameter makes joint continuity of both directions
part of the conclusion. The first coordinate is fixed throughout. -/
noncomputable def ambient (hk : K < 1) (hl : ∀ t, LipschitzWith K (D t))
    (hc : Continuous (fun p : T × E => D p.1 p.2)) : (T × E) ≃ₜ (T × E) where
  toFun p := (p.1,p.2 + D p.1 p.2)
  invFun p := (p.1,solve hk hl p.1 p.2)
  left_inv p := Prod.ext rfl (solve_add hk hl p.1 p.2)
  right_inv p := Prod.ext rfl (sub_eq_iff_eq_add.mp (solve_eq hk hl p.1 p.2)).symm
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add hc)
  continuous_invFun := continuous_fst.prodMk (continuous_solve hk hl hc)

/-- Ambient isotopy in the product formulation, relative to every fixed
subset on which the displacement vanishes. -/
theorem relative (hk : K < 1) (hl : ∀ t, LipschitzWith K (D t))
    (hc : Continuous (fun p : T × E => D p.1 p.2)) (t₀ : T)
    (h₀ : ∀ x, D t₀ x = 0) (A : Set E) (hA : ∀ t, ∀ x ∈ A, D t x = 0) :
    ∃ Φ : (T × E) ≃ₜ (T × E), (∀ t x, Φ (t,x) = (t,x+D t x)) ∧
      (∀ x, Φ (t₀,x) = (t₀,x)) ∧ (∀ t, ∀ x ∈ A, Φ (t,x) = (t,x)) := by
  refine ⟨ambient hk hl hc,fun _ _ => rfl, ?_, ?_⟩
  · intro x
    change (t₀,x+D t₀ x) = (t₀,x)
    rw [h₀,add_zero]
  · intro t x hx
    change (t,x+D t x) = (t,x)
    rw [hA t x hx,add_zero]

end VertexMotion
