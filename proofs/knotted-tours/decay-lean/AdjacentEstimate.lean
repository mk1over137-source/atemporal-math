/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import AdjacentRank
import AdjacentFold
import FourIndependent

/-! # Combining the two families of conditional experiments -/
open Trigap
open scoped BigOperators
namespace Adjacency
noncomputable section

/-- The number z is an average over a finite conditioning with at least 2ρn swaps
in each vector and exceptional probability at most exp(-ρn). This is a condition
on z alone. -/
def RankExperiment (ρ : ℝ) (n : ℕ) (t : ℝ) (z : ℂ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (r : ℕ)
      (f : Ω → Input r → ℝ) (bad : Ω → ℝ),
    2*ρ*n ≤ r ∧ (∀ w, 0 ≤ bad w) ∧ (∀ w, Triangular (f w) ∨ 1 ≤ bad w) ∧
    (𝔼 w, bad w) ≤ Real.exp (-ρ*n) ∧ z = 𝔼 w, 𝔼 x, phase (t * f w x)

theorem rank_bound {ρ : ℝ} {n : ℕ} {t : ℝ} {z : ℂ}
    (hρ : 0 < ρ) (h : RankExperiment ρ n t z) :
    ‖z‖ ≤ 2 * Real.exp (-ρ*n*|t - (round t:ℝ)|^2) := by
  obtain ⟨Ω,hΩ,ne,r,f,bad,hr,hb,hf,hp,rfl⟩ := h
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round t) 2
  refine (average f bad t hb hf).trans ?_
  rw [two_mul]
  apply add_le_add
  · rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg |t - (round t : ℝ)|)]
  · apply hp.trans
    rw [Real.exp_le_exp]
    have hh : |t - (round t:ℝ)| ^ 2 ≤ 1 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ ρ*n by positivity)]

/-- The number z is an average over independent records with per-group failure
probability at most one eighth. Only the strictly successful majority needs to
supply the expansion. This is a condition on z alone. -/
def Windows (b₀ b : ℝ) (n : ℕ) (t : ℝ) (z : ℂ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (g k m : ℕ)
      (f : (Fin g → Ω) → FourWalk.Input k m → ℝ) (bad : Fin g → Ω → Bool),
    g = ⌊b₀ * ((n : ℝ)^2 * |b*t - (round (b*t) : ℝ)|) ^ (1/6 : ℝ)⌋₊ ∧
    g ≤ 2*k ∧ m = FourWalk.width |b*t - (round (b*t) : ℝ)| ∧
    (∀ i, (𝔼 w, if bad i w then (1:ℝ) else 0) ≤ 1/8) ∧
    (∀ w : Fin g → Ω, 2 * (Finset.univ.filter fun i => bad i (w i)).card < g →
      FourWalk.Expansion b (f w)) ∧ z = 𝔼 w, 𝔼 x, phase (t * f w x)

private theorem relax {u C c A a x : ℝ} (h : x ≤ C * Real.exp (-c*u))
    (hC : C ≤ A) (hc : a ≤ c) (ha : 0 ≤ A) (hu : 0 ≤ u) :
    x ≤ A * Real.exp (-a*u) := by
  apply h.trans
  exact mul_le_mul hC (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hc) hu)) (Real.exp_pos _).le ha

/-- Decay at the unmultiplied frequency, including the points of resonance
of the factor sixteen, from two representations of the same average. -/
theorem petal_estimate {ρ b₀ : ℝ} (hρ : 0 < ρ) (hb₀ : 0 < b₀) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ {n : ℕ} {t : ℝ} {z : ℂ},
      0 < n → RankExperiment ρ n t z →
      (0 < |16*t - (round (16*t) : ℝ)| → Windows b₀ 16 n t z) →
      ‖z‖ ≤ A * Real.exp (-a * ((n:ℝ)^2 * |t - (round t : ℝ)|) ^ (1/6 : ℝ)) := by
  obtain ⟨C,c,hC,hc,h⟩ := FourWalk.independent_diagrams hb₀
  have hp : 0 < max 2 C := lt_max_of_lt_right hC
  have hq := lt_min hρ hc
  obtain ⟨A,a,ha,hb,hf⟩ := fold_decay hp hq
  refine ⟨A,a,ha,hb,?_⟩
  intro n t z hn hr hw
  apply hf hn
  · have hu : 0 ≤ (n:ℝ) * |t - (round t:ℝ)|^2 := by positivity
    simpa only [mul_assoc] using relax (u := (n:ℝ) * |t - (round t:ℝ)|^2)
      (by simpa only [mul_assoc] using rank_bound hρ hr)
      (le_max_left 2 C) (min_le_left ρ c) hp.le hu
  intro ht
  obtain ⟨Ω,hΩ,ne,g,k,m,f,bad,hg,hk,hm,hb',hex,rfl⟩ := hw ht
  exact relax (h ht hn hg hk hm f bad hb' hex)
    (le_max_right _ _) (min_le_right _ _) hp.le (by positivity)

end
end Adjacency
