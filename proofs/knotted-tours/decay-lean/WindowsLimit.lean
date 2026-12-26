/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude (Anthropic) wrote this Lean proof for the Hamiltonian knots manuscript.
It uses the modules developed by OpenAI Codex that are imported below.
-/

import FourComplete

/-! # Limits of finite window averages

The records of the petal and grid models are continuous. On paper their characteristic
functions are limits of the finite averages in `Windows`: round the records to a fine grid
and let the mesh tend to zero. The constants of the finite estimates are uniform, so the
estimates pass to the limit. That the two models are such limits is not proved here.
-/

open Trigap Filter Topology
namespace Adjacency

/-- The number z is a limit of finite averages of window expansions. -/
def WindowsLimit (b₀ b : ℝ) (n : ℕ) (t : ℝ) (z : ℂ) : Prop :=
  ∃ y : ℕ → ℂ, (∀ k, Windows b₀ b n t (y k)) ∧ Tendsto y atTop (𝓝 z)

/-- The exponent 1/6 for limits of finite averages. -/
theorem limit_estimate {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ {n : ℕ} {b t : ℝ} {z : ℂ},
      0 < n → 0 < |b*t - (round (b*t) : ℝ)| → WindowsLimit b₀ b n t z →
      ‖z‖ ≤ C * Real.exp (-d * ((n:ℝ)^2 * |b*t - (round (b*t) : ℝ)|) ^ (1/6 : ℝ)) := by
  obtain ⟨C,d,hC,hd,h⟩ := FourWalk.independent_diagrams hb₀
  refine ⟨C,d,hC,hd,?_⟩
  rintro n b t z hn ht ⟨y,hy,hz⟩
  refine le_of_tendsto hz.norm (Eventually.of_forall fun k => ?_)
  obtain ⟨Ω,hΩ,ne,g,r,m,f,bad,hg,hk,hm,hb,hf,e⟩ := hy k
  rw [e]
  exact h ht hn hg hk hm f bad hb hf

/-- The petal estimate if the window representation holds only in the limit. -/
theorem petal_limit {ρ b₀ : ℝ} (hρ : 0 < ρ) (hb₀ : 0 < b₀) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ {n : ℕ} {t : ℝ} {z : ℂ},
      0 < n → RankExperiment ρ n t z →
      (0 < |16*t - (round (16*t) : ℝ)| → WindowsLimit b₀ 16 n t z) →
      ‖z‖ ≤ A * Real.exp (-a * ((n:ℝ)^2 * |t - (round t : ℝ)|) ^ (1/6 : ℝ)) := by
  obtain ⟨C,c,hC,hc,h⟩ := limit_estimate hb₀
  have hp : 0 < max 2 C := lt_max_of_lt_right hC
  obtain ⟨A,a,ha,hb,hf⟩ := fold_decay hp (lt_min hρ hc)
  refine ⟨A,a,ha,hb,?_⟩
  intro n t z hn hr hw
  apply hf hn
  · refine (rank_bound hρ hr).trans
      (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hp.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg n)) (sq_nonneg _)
  · intro ht
    refine (h hn ht (hw ht)).trans
      (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hp.le)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity)

end Adjacency
