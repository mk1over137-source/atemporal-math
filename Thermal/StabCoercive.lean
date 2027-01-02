/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabDecay
public import Thermal.StabCompactEnergy

@[expose] public section

/-!
# Uniform entropy stability for centred data
-/

open MeasureTheory Filter Real
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Stability

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Set

variable {ν : Measure Circle} [ν.IsHaarMeasure]

private theorem scalar_bound {F T b D E : ℝ} (ht : 0 < T)
    (h : γ * T ≤ 2 * F + 2 * γ * D + (2 - γ) * E) (hf : F ≤ b * T) :
    γ ≤ 2 * b + 2 * γ * (D / T) + (2 - γ) * (E / T) := by
  field_simp
  linarith

private theorem impossible (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1) (hn : 0 < n)
    {ρ : ℕ → Circle → ℝ} {P : ℕ → (Fin n → Circle) → ℝ}
    (d : ∀ j, CircleData ν (P j) (ρ j)) (hz : ∀ j, circleModes ν (ρ j) 0 = 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hp : ∀ j, 0 < b j)
    (h1 : ∀ j, deficit ν γ (P j) (ρ j) < b j)
    (h2 : ∀ j, deficit ν γ (P j) (ρ j) < b j * size ν γ (P j) (ρ j)) :
    False := by
  let T j := size ν γ (P j) (ρ j)
  have ht (j) : 0 < T j := pos_of_mul_pos_right
    (((d j).nonneg hν hγ hg hn).trans_lt (h2 j)) (hp j).le
  have hmt (j) : marginal ν n (ρ j) ≤ T j := le_add_of_nonneg_left
    (((d j).nonneg hν hγ hg hn).trans ((d j).upper hν hγ hg hn))
  have hd := decay hν hγ hg hn d hz hb ht (fun j => (h1 j).le) (fun j => (h2 j).le)
  have ha := energy_over_entropy ν hν hn (fun j => (d j).hρ) (fun j => (d j).h0)
    (fun j => (d j).mass_eq) (fun j => (d j).hS) ht hmt (fun k => (hd k).1) (fun k => (hd k).2)
  have he := marginal_comparison_limit ν hν hγ.le hn (fun j => (d j).hρ) (fun j => (d j).h0)
    (fun j => (d j).mass_eq) (fun j => (d j).hS) hmt (fun k => (hd k).2)
  have hl := ((hb.const_mul 2).add (ha.const_mul (2 * γ))).add (he.const_mul (2 - γ))
  simp only [mul_zero, add_zero] at hl
  exact hγ.not_ge (ge_of_tendsto hl (Eventually.of_forall fun j =>
    scalar_bound (ht j) ((d j).compare hγ hg hn) (h2 j).le))

/-- Uniform control of both relative entropies for all centred frames. -/
theorem coercive (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → circleModes ν ρ 0 = 0 → deficit ν γ P ρ < c →
      c * size ν γ P ρ ≤ deficit ν γ P ρ := by
  by_contra! h
  let b (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)
  have hp (j) : 0 < b j := by unfold b; positivity
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P ρ d hz h1 h2 using fun j => h (b j) (hp j)
  exact impossible hν hγ hg hn d hz hb hp h1 h2

end Thermal.Stability
