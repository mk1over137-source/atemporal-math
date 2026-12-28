/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.GradedWeighted
import Thermal.GradedCompletion

/-!
# Analytic degree in the weighted circle space

The degree identity and its projected form hold on the graph closure of
symmetric polynomials. The two convergence hypotheses are stated directly
for polynomial evaluations and their ordinary Euler derivatives.
-/

open MeasureTheory MvPolynomial UniformSpace Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Thermal.Weighted

variable {n : ℕ} (ν : Measure Circle) [ν.IsHaarMeasure] {γ : ℝ} (hγ : 0 < γ)

/-- Hilbert completion in the actual weighted norm. Its scalar field here is ℝ. -/
abbrev Space (n : ℕ) :=
  letI cd := core ν hγ.le n
  letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  @UniformSpace.Completion (MvPolynomial (Fin n) ℂ) (PseudoMetricSpace.toUniformSpace
    (self := SeminormedAddCommGroup.toPseudoMetricSpace))


/-- Install locally when using projections in this completion. -/
abbrev spaceInner (n : ℕ) : InnerProductSpace ℝ (Space ν hγ n) :=
  letI cd := core ν hγ.le n
  letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  letI := InnerProductSpace.ofCore cd.toCore
  Completion.innerProductSpace (𝕜 := ℝ) (E := MvPolynomial (Fin n) ℂ)

attribute [local instance] spaceInner

/-- Include each polynomial into the completed weighted space. -/
def embed : MvPolynomial (Fin n) ℂ →ₗ[ℝ] Space ν hγ n :=
  letI cd := core ν hγ.le n
  letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  letI := InnerProductSpace.ofCore cd.toCore
  (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap

theorem inner_embed (p q : MvPolynomial (Fin n) ℂ) :
    ⟪embed ν hγ p, embed ν hγ q⟫_ℝ = (pairing ν γ p q).re := by
  let cd := core ν hγ.le n
  let := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  let := InnerProductSpace.ofCore cd.toCore
  exact Completion.inner_coe (𝕜 := ℝ) p q

/-- Coordinate shift on the weighted completion. -/
def forwardC (i : Fin n) : Space ν hγ n →ₗᵢ[ℝ] Space ν hγ n :=
  letI cd := core ν hγ.le n
  letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  letI := InnerProductSpace.ofCore cd.toCore
  ((shiftSystem ν hγ n).M i).completion

/-- Its bounded Hilbert adjoint. -/
def backwardC (i : Fin n) : Module.End ℝ (Space ν hγ n) :=
  (ContinuousLinearMap.adjoint (forwardC ν hγ i).toContinuousLinearMap).toLinearMap

theorem forwardC_embed (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    forwardC ν hγ i (embed ν hγ p) = embed ν hγ (X i * p) := by
  let cd := core ν hγ.le n
  let := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  let := InnerProductSpace.ofCore cd.toCore
  exact ((shiftSystem ν hγ n).M i).completion_apply_coe p

theorem backwardC_embed (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    backwardC ν hγ i (embed ν hγ p) = embed ν hγ (backward ν hγ.le i p) := by
  let cd := core ν hγ.le n
  let := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  let := InnerProductSpace.ofCore cd.toCore
  exact (shiftSystem ν hγ n).Bc_coe i p

/-- Graph-limit version of (2) for the weighted torus. -/
theorem analytic_degree (hγ' : γ ≤ 1) {p : ℕ → MvPolynomial (Fin n) ℂ}
    (hs : ∀ j i l, rename (Equiv.swap i l) (p j) = p j)
    {x y : Space ν hγ n}
    (hp : Tendsto (fun j => embed ν hγ (p j)) atTop (𝓝 x))
    (he : Tendsto (fun j => embed ν hγ (∑ i, X i * pderiv i (p j))) atTop (𝓝 y)) :
    HasSum (fun k : ℕ => γ * ‖∑ i, (backwardC ν hγ i ^ (k + 1)) x‖ ^ 2 +
      (1 - γ) * ∑ i, ‖(backwardC ν hγ i ^ (k + 1)) x‖ ^ 2) ⟪x, y⟫_ℝ := by
  let cd := core ν hγ.le n
  let := InnerProductSpace.Core.toNormedAddCommGroup (cd := cd)
  let := InnerProductSpace.ofCore cd.toCore
  let A := shiftSystem ν hγ n
  have hX (j : ℕ) : A.euler (p j) = ∑ i, X i * pderiv i (p j) := by
    rw [ShiftSystem.euler, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => Polynomial.angular_invariant (γ : ℂ) i (hs j i)
  apply A.degree_hasSum (p := p) hγ.le hγ' hs
  · exact fun j => ⟨(p j).totalDegree, backward_cutoff ν hγ.le (p j)⟩
  · exact hp
  · simp_rw [hX]
    exact he

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The forward maps uniquely determine the backward maps in any compression. -/
theorem compression_adjoint (a : Compression (Space ν hγ n) F n)
    (hm : ∀ i, a.M i = (forwardC ν hγ i).toLinearMap) :
    a.B = backwardC ν hγ := by
  funext i
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [a.adj, hm]
  exact (ContinuousLinearMap.adjoint_inner_left (forwardC ν hγ i).toContinuousLinearMap y x).symm

/-- Formula (4) on the completion from polynomial graph approximation and
the scalar Hardy coefficients. The angular operators have disappeared
from the hypotheses and there is no assumed degree or shift identity. -/
theorem projected_degree (hγ' : γ ≤ 1) (a : Compression (Space ν hγ n) F n)
    (hm : ∀ i, a.M i = (forwardC ν hγ i).toLinearMap)
    {p : ℕ → MvPolynomial (Fin n) ℂ} (hs : ∀ j i l, rename (Equiv.swap i l) (p j) = p j)
    {y : Space ν hγ n}
    (hp : Tendsto (fun j => embed ν hγ (p j)) atTop (𝓝 a.G))
    (he : Tendsto (fun j => embed ν hγ (∑ i, X i * pderiv i (p j))) atTop (𝓝 y))
    {c : ℕ → ℂ} (hf : Summable fun j : ℕ => (j : ℝ) * ‖c j‖ ^ 2)
    (hc : ∀ k : ℕ, ‖(a.T ^ (k + 1)) a.b‖ ^ 2 =
      ∑' j, if k < j then ‖c j‖ ^ 2 else 0) :
    Summable (fun k => ‖a.q k‖ ^ 2) ∧
      HasSum (a.loss γ) (⟪a.G, y⟫_ℝ -
        (γ * ∑' k, ‖a.q k‖ ^ 2) - (1 - γ) * n *
          ∑' j : ℕ, (j : ℝ) * ‖c j‖ ^ 2) := by
  have h := analytic_degree ν hγ hγ' hs hp he
  rw [← compression_adjoint ν hγ a hm] at h
  exact a.projected_degree hγ hγ' h
    ((hardy_tails (fun i => sq_nonneg ‖c i‖) hf).congr_fun hc)

end Thermal.Weighted
