/-
Authors: Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
AI-assisted proof development and formalisation by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.GibbsBounds
public import Thermal.GibbsLimit
public import Thermal.Normalization

@[expose] public section

/-!
# One-sided limit of the logarithmic partition function

The reference ensemble is specified through the factorisation of its positive-time
partition integral. Outside positive time one may extend the paths by their limiting
values. The proof uses only the right-hand limits.
-/

open MeasureTheory Filter Real Topology

namespace Thermal

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- Analytic inputs for the transfer from normalised Haar to angle measure. -/
structure BoundaryInputs (ν : Measure X) (ref : Measure (Fin n → X)) (γ : ℝ)
    (Δ : (Fin n → X) → ℝ) (ρ U : X → ℝ) (V p : ℝ → X → ℝ) (C : ℝ) where
  lower : 0 ≤ γ
  upper : γ ≤ 1
  vandermonde : Measurable fun x ↦ Δ x ^ (2 * γ)
  bounded : ∃ B, ∀ x, |Δ x ^ (2 * γ)| ≤ B
  potential : Measurable U
  approximant : ∀ s, Measurable (V s)
  potentialBound : ∃ A, (∀ s x, V s x ≤ A) ∧ ∀ x, U x ≤ A
  potentialLimit : ∀ᵐ x ∂ν, Tendsto (fun s ↦ V s x) (𝓝[>] 0) (𝓝 (U x))
  density : Measurable ρ
  approxDensity : ∀ s, Measurable (p s)
  nonneg : ∀ x, 0 ≤ ρ x
  approxNonneg : ∀ s x, 0 ≤ p s x
  finite : Integrable ρ ν
  approxFinite : ∀ s, Integrable (p s) ν
  densityLimit : ∀ᵐ x ∂ν, Tendsto (fun s ↦ p s x / (2 * π)) (𝓝[>] 0) (𝓝 (ρ x / n))
  normLimit : Tendsto (fun s ↦ ∫ x, |p s x / (2 * π) - ρ x / n| ∂ν) (𝓝[>] 0) (𝓝 0)
  reference : ref = ensemble ν Δ γ C

variable {ν : Measure X} [IsFiniteMeasure ν] {ref : Measure (Fin n → X)} {γ C : ℝ}
  {Δ : (Fin n → X) → ℝ} {ρ U : X → ℝ} {V p : ℝ → X → ℝ}

private theorem boundary_factors (h : BoundaryInputs ν ref γ Δ ρ U V p C) :
    let u x := exp (2 * γ * U x) * (ρ x / n) ^ (1 - γ)
    let t s x := exp (2 * γ * V s x) * (p s x / (2 * π)) ^ (1 - γ)
    Integrable u ν ∧ (∀ s, Integrable (t s) ν) ∧
      Tendsto (fun s ↦ ∫ x, |t s x - u x| ∂ν) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hV, hU⟩ := h.potentialBound
  have hγ : 0 ≤ 2 * γ := mul_nonneg (by norm_num) h.lower
  have hδ := sub_nonneg.mpr h.upper
  have hδ' := sub_le_self (1 : ℝ) h.lower
  have bound {r : ℝ} (hr : r ≤ A) : |exp (2 * γ * r)| ≤ exp (2 * γ * A) := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hγ)
  have hp s x := div_nonneg (h.approxNonneg s x) (show 0 ≤ 2 * π by positivity)
  have hq x := div_nonneg (h.nonneg x) (Nat.cast_nonneg n)
  have ht s x := bound (hV s x)
  have hu x := bound (hU x)
  have hp' s := (h.approxDensity s).div_const (2 * π)
  have hq' := h.density.div_const (n : ℝ)
  have ht' s := ((h.approximant s).const_mul (2 * γ)).exp
  have hu' := (h.potential.const_mul (2 * γ)).exp
  have hi s := (h.approxFinite s).div_const (2 * π)
  have hj := h.finite.div_const (n : ℝ)
  refine ⟨integrable_tilt_power hδ hδ' hq hu hj hq' hu',
    fun s ↦ integrable_tilt_power hδ hδ' (hp s) (ht s) (hi s) (hp' s) (ht' s), ?_⟩
  refine tendsto_tilt_power hδ hδ' hp hq ht hu hp' ht' hq' hu' hi hj
    h.densityLimit ?_ h.normLimit
  exact h.potentialLimit.mono fun _ hx ↦ (hx.const_mul (2 * γ)).rexp

/-- The angle-measure Gibbs weight is integrable even when the density has zeros. -/
theorem BoundaryInputs.integrable (h : BoundaryInputs ν ref γ Δ ρ U V p C) :
    Integrable (gibbsWeight γ Δ ρ U) (Measure.pi fun _ : Fin n ↦ ν) := by
  obtain ⟨B, hB⟩ := h.bounded
  obtain ⟨hi, -⟩ := boundary_factors h
  have ht := Integrable.fintype_prod (μ := fun _ : Fin n ↦ ν)
    (f := fun _ x ↦ exp (2 * γ * U x) * (ρ x / n) ^ (1 - γ)) fun _ ↦ hi
  exact ht.bdd_mul h.vandermonde.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))

/-- Boundary limit for the log partition, with the angle-measure correction. -/
theorem log_boundary (h : BoundaryInputs ν ref γ Δ ρ U V p C)
    (hd : ∀ x, 0 ≤ Δ x) (hp : ∀ s, 0 < s → ∀ x, 0 < p s x)
    (hmass : (∫ x, gibbsWeight γ Δ ρ U x ∂Measure.pi (fun _ : Fin n ↦ ν)) ≠ 0) :
    Tendsto (fun s ↦ log (partition ref γ V p s)) (𝓝[>] 0)
      (𝓝 (log (∫ x, gibbsWeight γ Δ ρ U x ∂Measure.pi (fun _ : Fin n ↦ ν)) - C)) := by
  obtain ⟨B, hB⟩ := h.bounded
  obtain ⟨hi, ht, htend⟩ := boundary_factors h
  have hw := tendsto_weighted_product ht hi htend h.vandermonde hB
  unfold gibbsWeight at hmass
  have he := (hw.const_mul (exp (-C))).log (mul_ne_zero (exp_pos _).ne' hmass)
  rw [log_mul (exp_pos _).ne' hmass, log_exp, neg_add_eq_sub] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [h.reference, partition_scale h.vandermonde hd (hp s hs)]

end Thermal
