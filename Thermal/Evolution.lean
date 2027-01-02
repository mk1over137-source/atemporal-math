/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Slice
public import Thermal.FlowDerivative
public import Thermal.FlowRate

@[expose] public section

/-!
# The partition inequality from a positive-time realisation

Use the actual derivative of the log integral, the differentiated Fourier series,
and the positive-time shift and kernel representations. All boundary and model
hypotheses are visible. This is an earlier abstract reduction. For the concrete gas
see Thermal.PoissonEvolution and Thermal.AllTemperatures.
-/

open MeasureTheory Filter Topology Real
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Thermal

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace X]
  {n : ℕ} {γ : ℝ} {ω : Measure X} {t : ℕ → ℂ}

/-- A regular path and its equilibrium normalization. The
reference joint measure is the unperturbed ensemble law. The hypotheses do
not include monotonicity, any bound on the partition function, or a dual inequality. -/
structure Evolution (n : ℕ) (γ : ℝ) (X : Type*) [MeasurableSpace X] (t : ℕ → ℂ) where
  /-- Joint reference measure. -/
  ref : Measure (Fin n → X)
  /-- Evolved potential. -/
  V : ℝ → X → ℝ
  /-- Time derivative of V. -/
  V' : ℝ → X → ℝ
  /-- Evolved density relative to Haar probability. -/
  p : ℝ → X → ℝ
  /-- Time derivative of p. -/
  p' : ℝ → X → ℝ
  finite : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖t k‖ ^ 2
  regular (s : ℝ) : 0 < s → TiltRegular ref γ V V' p p' s
  equilibrium : Tendsto (partition ref γ V p) atTop (𝓝 1)

namespace Evolution

variable (a : Evolution n γ X t)

/-- The quantity L from the paper. -/
def gap (s : ℝ) : ℝ := log (partition a.ref γ a.V a.p s) - γ * fourierCost t s

/-- Its derivative, before completing the squares. -/
def rate (s : ℝ) : ℝ :=
  logPartitionRate a.ref γ a.V a.V' a.p a.p' s + 2 * γ * ∑' k, ‖radialMode t s k‖ ^ 2

theorem derivative (s : ℝ) (hs : 0 < s) : HasDerivAt a.gap (a.rate s) s := by
  refine ((a.regular s hs).hasDerivAt.sub
    ((hasDerivAt_fourierCost a.finite hs).const_mul γ)).congr_deriv ?_
  unfold rate
  ring

theorem right_limit {z : ℝ}
    (hz : Tendsto (fun s => log (partition a.ref γ a.V a.p s)) (𝓝[>] 0) (𝓝 z)) :
    Tendsto a.gap (𝓝[>] 0)
      (𝓝 (z - γ * ∑' k : ℕ, ((k : ℝ) + 1) * ‖t k‖ ^ 2)) :=
  hz.sub ((tendsto_fourierCost_zero a.finite).const_mul γ)

theorem limit : Tendsto a.gap atTop (𝓝 0) := by
  have h := (a.equilibrium.log one_ne_zero).sub
    ((tendsto_fourierCost_atTop a.finite).const_mul γ)
  unfold gap
  simpa only [log_one, mul_zero, sub_zero] using h

variable [MetricSpace X]

/-- Realisation of the derivative at each strictly positive time. -/
abbrev Model (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ω : Measure X) :=
  ∀ s, 0 < s → Σ u : Slice E F n γ ω (radialMode t s),
    RateInputs a.ref ω γ a.V a.V' a.p a.p' s (radialMode t s) u.a.q u.C

theorem rate_nonneg (model : a.Model E F ω)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (s : ℝ) (hs : 0 < s) :
    0 ≤ a.rate s :=
  ((model s hs).1.data (model s hs).2.derivative hγ hγ'
    (summable_radialMode a.finite hs)).nonneg hγ.le hγ'

/-- The logarithmic partition estimate (6), including nonsmooth endpoints
given as right limits. -/
theorem bound (model : a.Model E F ω)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) {z : ℝ}
    (hz : Tendsto (fun s => log (partition a.ref γ a.V a.p s)) (𝓝[>] 0) (𝓝 z)) :
    z ≤ γ * ∑' k : ℕ, ((k : ℝ) + 1) * ‖t k‖ ^ 2 :=
  sub_nonpos.mp (flow_boundary_le a.derivative (a.rate_nonneg model hγ hγ')
    (a.right_limit hz) a.limit)

end Evolution

end Thermal
