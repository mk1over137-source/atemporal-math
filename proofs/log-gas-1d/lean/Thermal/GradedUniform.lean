/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.GradedLimit
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Star

/-!
# Uniform approximations and the angular energy integral

A uniform limit of torus polynomials gives a canonical vector in the
weighted completion. Pairings of two such vectors are the actual weighted
integrals. This identifies the Euler form whenever the derivatives also
converge uniformly.
-/

open MeasureTheory MvPolynomial Filter Topology
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Thermal.Weighted

attribute [local instance] spaceInner

variable {n : ℕ}

/-- Evaluation as a continuous map on the compact torus. -/
def boundary (p : MvPolynomial (Fin n) ℂ) : C(Fin n → Circle, ℂ) :=
  ⟨_, continuous_eval_torus p⟩

theorem boundary_sub (p q : MvPolynomial (Fin n) ℂ) :
    boundary (p - q) = boundary p - boundary q := by
  ext z
  exact map_sub (eval (fun i => (z i : ℂ))) p q

/-- Weighted sesquilinear form for continuous boundary values. -/
def integralPair (ν : Measure Circle) (γ : ℝ) (f g : C(Fin n → Circle, ℂ)) : ℂ :=
  ∫ z, ((chordProduct z ^ (2 * γ) : ℝ) : ℂ) * conj (f z) * g z
    ∂Measure.pi (fun _ : Fin n => ν)

private theorem uniform_integral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (fun f : C(X, ℂ) => ∫ z, f z ∂μ) := by
  have h := continuous_integral.comp (ContinuousMap.toLp (E := ℂ) 1 μ ℝ).continuous
  exact h.congr fun f => integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f)

variable (ν : Measure Circle) [ν.IsHaarMeasure] {γ : ℝ} (hγ : 0 < γ)

include hγ in
theorem integralPair_limit {ι : Type*} {l : Filter ι} {a b : ι → C(Fin n → Circle, ℂ)}
    {f g : C(Fin n → Circle, ℂ)} (ha : Tendsto a l (𝓝 f)) (hb : Tendsto b l (𝓝 g)) :
    Tendsto (fun j => integralPair ν γ (a j) (b j)) l (𝓝 (integralPair ν γ f g)) := by
  let w : C(Fin n → Circle, ℂ) :=
    ⟨_, Complex.continuous_ofReal.comp (continuous_weight hγ.le)⟩
  have h := (ha.star.const_mul w).mul hb
  let μ := Measure.pi (fun _ : Fin n => ν)
  let L := fun a : C(Fin n → Circle, ℂ) => ∫ z, a z ∂μ
  have hL : Continuous L := uniform_integral μ
  have he (a b : C(Fin n → Circle, ℂ)) : integralPair ν γ a b = L (w * star a * b) := rfl
  simp_rw [he]
  exact (hL.tendsto _).comp h

private theorem dist_embed (p q : MvPolynomial (Fin n) ℂ) :
    dist (embed ν hγ p) (embed ν hγ q) =
      Real.sqrt (integralPair ν γ (boundary p - boundary q) (boundary p - boundary q)).re := by
  rw [dist_eq_norm, ← map_sub, ← boundary_sub]
  change _ = Real.sqrt (pairing ν γ (p - q) (p - q)).re
  rw [← inner_embed ν hγ, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- A uniform limit is represented by a vector of the weighted completion. -/
theorem embed_limit {p : ℕ → MvPolynomial (Fin n) ℂ} {f : C(Fin n → Circle, ℂ)}
    (hp : Tendsto (fun j => boundary (p j)) atTop (𝓝 f)) :
    ∃ x : Space ν hγ n, Tendsto (fun j => embed ν hγ (p j)) atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hd : Tendsto (fun j : ℕ × ℕ => boundary (p j.1) - boundary (p j.2)) atTop (𝓝 (f - f)) := by
    rw [← prod_atTop_atTop_eq]
    exact (hp.comp tendsto_fst).sub (hp.comp tendsto_snd)
  have h := (integralPair_limit ν hγ hd hd).re.sqrt
  have hz : integralPair ν γ (f - f) (f - f) = 0 := by simp [integralPair]
  rw [hz, map_zero, Real.sqrt_zero] at h
  simp_rw [dist_embed]
  exact h

/-- Identify the weighted Hilbert pairing of two realized uniform limits. -/
theorem inner_limit {p q : ℕ → MvPolynomial (Fin n) ℂ} {f g : C(Fin n → Circle, ℂ)}
    {x y : Space ν hγ n}
    (hp : Tendsto (fun j => boundary (p j)) atTop (𝓝 f))
    (hq : Tendsto (fun j => boundary (q j)) atTop (𝓝 g))
    (hx : Tendsto (fun j => embed ν hγ (p j)) atTop (𝓝 x))
    (hy : Tendsto (fun j => embed ν hγ (q j)) atTop (𝓝 y)) :
    ⟪x, y⟫_ℝ = (integralPair ν γ f g).re := by
  have h := hx.inner (𝕜 := ℝ) hy
  simp_rw [inner_embed] at h
  exact tendsto_nhds_unique h (integralPair_limit ν hγ hp hq).re

/-- The right side in the analytic degree identity is the actual Euler
integral if the polynomials and their derivatives converge uniformly. -/
theorem degree_integral (hγ' : γ ≤ 1) {p : ℕ → MvPolynomial (Fin n) ℂ}
    (hs : ∀ j i l, rename (Equiv.swap i l) (p j) = p j)
    {f g : C(Fin n → Circle, ℂ)}
    (hp : Tendsto (fun j => boundary (p j)) atTop (𝓝 f))
    (he : Tendsto (fun j => boundary (∑ i, X i * pderiv i (p j))) atTop (𝓝 g)) :
    ∃ x : Space ν hγ n, Tendsto (fun j => embed ν hγ (p j)) atTop (𝓝 x) ∧
      HasSum (fun k : ℕ => γ * ‖∑ i, (backwardC ν hγ i ^ (k + 1)) x‖ ^ 2 +
        (1 - γ) * ∑ i, ‖(backwardC ν hγ i ^ (k + 1)) x‖ ^ 2) (integralPair ν γ f g).re := by
  obtain ⟨x, hx⟩ := embed_limit ν hγ hp
  obtain ⟨y, hy⟩ := embed_limit ν hγ he
  refine ⟨x, hx, ?_⟩
  rw [← inner_limit ν hγ hp he hx hy]
  exact analytic_degree ν hγ hγ' hs hx hy

end Thermal.Weighted
