/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Degree
public import Thermal.Flow
public import Thermal.FlowTangent

@[expose] public section

/-!
# A positive time in the flow

Connect the shift identity to the derivative. The assumptions below are
the operator model, the scalar Parseval and kernel representations, and
the two logarithmic differentiations. The positivity conclusion is derived.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Thermal

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace X] [MeasurableSpace X]
  {n : ℕ} {γ : ℝ} {ω : Measure X} {w : ℕ → ℂ} {d : ℝ}

/-- Inputs at one positive time. The degree is evaluated before subtracting the Fourier cost. -/
structure Slice (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (n : ℕ) (γ : ℝ)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] (ω : Measure X) (w : ℕ → ℂ) where
  /-- Angular operators and shifts. -/
  op : ShiftSystem (Fin n) E γ
  /-- The invariant one-variable models. -/
  a : Compression E F n
  backward : op.B = a.B
  symm : ∀ i j, op.S i j a.G = a.G
  /-- Polynomial approximants to the product vector. -/
  poly : ℕ → E
  approx : Tendsto (fun j : ℕ => ((j : ℝ) + 1) * ‖a.G - poly j‖) atTop (𝓝 0)
  nilp : ∀ j i, (op.B i ^ j) (poly j) = 0
  /-- Coefficients of the scalar outer function. -/
  coeff : ℕ → ℂ
  finite : Summable fun j : ℕ => (j : ℝ) * ‖coeff j‖ ^ 2
  parseval (k : ℕ) : ‖(a.T ^ (k + 1)) a.b‖ ^ 2 =
    ∑' j, if k < j then ‖coeff j‖ ^ 2 else 0
  /-- One-coordinate tilted density. -/
  m : X → ℝ
  /-- One-coordinate input density. -/
  p : X → ℝ
  m_pos : ∀ x, 0 < m x
  p_pos : ∀ x, 0 < p x
  /-- Mean of the logarithmic multiplier. -/
  A : ℝ
  /-- Mean of the ratio of the multiplier to the input. -/
  C : ℝ
  kernel : (∑' j : ℕ, (j : ℝ) * ‖coeff j‖ ^ 2) - (A + C) / 2 =
    ∫ z, tangentKernel m p z ∂ω.prod ω
  euler : (∑ i, ⟪a.G, op.X i a.G⟫_ℝ) = γ * (∑' k, (w k * a.q k).re) + (1 - γ) * n / 2 * A

namespace Slice

variable (u : Slice E F n γ ω w)

/-- Exact squared projection loss, with summability proved from the degree identity. -/
theorem projection (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    Summable (fun k => ‖u.a.q k‖ ^ 2) ∧
      HasSum (u.a.loss γ) ((∑ i, ⟪u.a.G, u.op.X i u.a.G⟫_ℝ) -
        (γ * ∑' k, ‖u.a.q k‖ ^ 2) - (1 - γ) * n *
          ∑' j : ℕ, (j : ℝ) * ‖u.coeff j‖ ^ 2) := by
  have hs := shift_hasSum u.op u.symm hγ.le hγ' u.approx u.nilp
  rw [u.backward] at hs
  exact u.a.projected_degree hγ hγ' hs
    ((hardy_tails (fun i => sq_nonneg ‖u.coeff i‖) u.finite).congr_fun
      u.parseval)

/-- The Fourier cost has derivative minus twice the sum in this expression. -/
def data
    (hd : d / 2 = -γ * (∑' k, (w k * u.a.q k).re) - (1 - γ) * n / 2 * u.C)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (sw : Summable fun k => ‖w k‖ ^ 2) :
    FlowData (d + 2 * γ * ∑' k, ‖w k‖ ^ 2) γ n where
  w := w
  q := u.a.q
  E := ∑ i, ⟪u.a.G, u.op.X i u.a.G⟫_ℝ
  B := ∑' j : ℕ, (j : ℝ) * ‖u.coeff j‖ ^ 2
  R := ∑' k, u.a.loss γ k
  A := u.A
  C := u.C
  sw := sw
  sq := (u.projection hγ hγ').1
  degree := by rw [(u.projection hγ hγ').2.tsum_eq]; ring
  logDeriv := u.euler
  variation := by linarith [hd]
  remainder := tsum_nonneg (u.a.loss_nonneg hγ.le hγ')
  tangent := sub_nonneg.mp (u.kernel.symm ▸ tangent_nonneg (μ := ω) u.m_pos u.p_pos)

/-- Saturation fixes every Fourier mode and both families of projections.
Normalisation of the densities turns equality in the tangent into m = p. -/
theorem saturated [SFinite ω]
    (hd : d / 2 = -γ * (∑' k, (w k * u.a.q k).re) - (1 - γ) * n / 2 * u.C)
    (hγ : 0 < γ) (hγ' : γ < 1) (hn : 0 < n)
    (sw : Summable fun k => ‖w k‖ ^ 2) (hz : d + 2 * γ * (∑' k, ‖w k‖ ^ 2) = 0)
    (mm : ∫ x, u.m x ∂ω = 1) (mp : ∫ x, u.p x ∂ω = 1)
    (hi : Integrable (tangentKernel u.m u.p) (ω.prod ω)) :
    (∀ k, w k = conj (u.a.q k)) ∧ u.m =ᵐ[ω] u.p ∧
      (∑ i, u.a.B i u.a.G) = u.a.K (u.a.q 0) ∧ ∀ i, u.a.B i u.a.G = u.a.J i (u.a.T u.a.b) := by
  obtain ⟨he, hr, ht⟩ := (u.data hd hγ hγ'.le sw).eq_of_zero hγ hγ' hn hz
  have hr' : ∑' k, u.a.loss γ k = 0 := hr
  have hz' := (u.projection hγ hγ'.le).2.summable.hasSum
  rw [hr'] at hz'
  refine ⟨he, eq_of_tangent_zero u.m_pos u.p_pos mm mp hi ?_, ?_⟩
  · rw [← u.kernel]
    exact sub_eq_zero.mpr ht
  · simpa using u.a.exact_of_no_loss hγ hγ' hz' 0

end Slice

end Thermal
