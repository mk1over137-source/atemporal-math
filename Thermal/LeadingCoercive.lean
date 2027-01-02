/-
Copyright (c) 2026–2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTangent
public import Thermal.LeadingMode

@[expose] public section

/-!
# Uniform small-deficit coercivity
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Set

variable {ν : Measure Circle} [ν.IsHaarMeasure]

private theorem scalar_bound {F T b D E : ℝ} (ht : 0 < T)
    (h : γ * T ≤ 2 * F + 2 * γ * D + (2 - γ) * E) (hf : F ≤ b * T) :
    γ ≤ 2 * b + 2 * γ * (D / T) + (2 - γ) * (E / T) := by
  field_simp
  linarith

private theorem impossible (hν : ν.real univ = 2 * π) (hn : 0 < n)
    {a c g : ℝ} (ha : 0 < a) (hc : c < 1) {γ : ℕ → ℝ}
    (hγ : ∀ j, γ j ∈ Icc a c) (hl : Tendsto γ atTop (𝓝 g))
    {ρ : ℕ → Circle → ℝ} {P : ℕ → (Fin n → Circle) → ℝ}
    (d : ∀ j, CircleData ν (P j) (ρ j)) (hz : ∀ j, circleModes ν (ρ j) 0 = 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hp : ∀ j, 0 < b j)
    (h1 : ∀ j, deficit ν (γ j) (P j) (ρ j) < b j)
    (h2 : ∀ j, deficit ν (γ j) (P j) (ρ j) < b j * size ν (γ j) (P j) (ρ j)) :
    False := by
  have hp' (j) := ha.trans_le (hγ j).1
  have hg (j) := (hγ j).2.trans_lt hc
  have h₀ := ha.trans_le (ge_of_tendsto hl (Eventually.of_forall fun j => (hγ j).1))
  let T j := size ν (γ j) (P j) (ρ j)
  have ht (j) : 0 < T j := pos_of_mul_pos_right
    (((d j).nonneg hν (hp' j) (hg j) hn).trans_lt (h2 j)) (hp j).le
  have hmt (j) : marginal ν n (ρ j) ≤ T j := le_add_of_nonneg_left
    (((d j).nonneg hν (hp' j) (hg j) hn).trans ((d j).upper hν (hp' j) (hg j) hn))
  have hd := decay_compact hν ha hc hγ hn d hz hb ht (fun j => (h1 j).le) (fun j => (h2 j).le)
  have ha := energy_over_entropy ν hν hn (fun j => (d j).hρ) (fun j => (d j).h0)
    (fun j => (d j).mass_eq) (fun j => (d j).hS) ht hmt (fun k => (hd k).1) (fun k => (hd k).2)
  have he := marginal_comparison_moving ν hν hp' h₀ hl hn (fun j => (d j).hρ) (fun j => (d j).h0)
    (fun j => (d j).mass_eq) (fun j => (d j).hS) hmt (fun k => (hd k).2)
  have hr := ((hb.const_mul 2).add ((hl.const_mul 2).mul ha)).add ((hl.const_sub 2).mul he)
  simp only [mul_zero, add_zero] at hr
  exact h₀.not_ge (le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun j =>
    scalar_bound (ht j) ((d j).compare (hp' j) (hg j) hn) (h2 j).le))

/-- Stability near equality for a fixed size, on any compact interior interval. -/
theorem coercive_compact (hν : ν.real univ = 2 * π) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ Icc a b, ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → circleModes ν ρ 0 = 0 → deficit ν γ P ρ < c →
      c * size ν γ P ρ ≤ deficit ν γ P ρ := by
  by_contra! h
  let u (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)
  have hp (j) : 0 < u j := by unfold u; positivity
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose γ hγ P ρ d hz h1 h2 using fun j => h (u j) (hp j)
  obtain ⟨g, -, f, hf, ht⟩ := isCompact_Icc.tendsto_subseq hγ
  exact impossible (γ := γ ∘ f) (ρ := ρ ∘ f) (P := P ∘ f) hν hn ha hb
    (fun j => hγ (f j)) ht (fun j => d (f j)) (fun j => hz (f j)) (hu.comp hf.tendsto_atTop)
    (fun j => hp (f j)) (fun j => h1 (f j)) (fun j => h2 (f j))

end Thermal.Stability.Rate.Leading
