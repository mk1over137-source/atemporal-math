/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SharpSum
import SharpDecay
import DyadicBridge
import ShuffleTourBound

/-! # Conditional Fourier level counts at all integer scales -/

open Equiv Finset EightTrials CassonGauss ShuffleCS Trigap DyadicPack
open scoped BigOperators
namespace SharpTour
noncomputable section

variable {n K : ℕ} (C : Cross (Fin n)) (ω : Perm (Fin n)) (tie : Tie n)

/-- Absolute conditional characteristic function on a dyadic grid. -/
def height (K a : ℕ) : ℝ :=
  ‖𝔼 y, phase (((a:ℝ)/2^K) * scoreTour le_rfl ω C tie y)‖

theorem height_le (a : ℕ) : height C ω tie K a ≤ 1 := by
  unfold height
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (norm_sum_le _ _).trans
  simp only [phase,Complex.norm_exp_ofReal_mul_I,sum_const,card_univ,nsmul_eq_mul]
  simp

theorem cost_exists {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {m J L : ℕ} (A : Cross (Fin m)) (v : Perm (Fin m)) (p : Tie m),
      Reciprocal A → 0 < L → L ≤ m/16 →
      {a ∈ range (2^J) | D / (L:ℝ)^16 < height A v p J a} ⊆
        grid (DyadicBridge.event A v (Nat.sqrt ((m/16/L)^3)) η (1 / (L:ℝ)^1024)) J := by
  obtain ⟨D,hD,hd⟩ := power_cutoff (rate_pos hη (show 0 < η^2/(8*36^2) by positivity))
  refine ⟨D,hD,?_⟩
  classical
  intro m J L A v p hr hL hN a ha
  obtain ⟨ha,hgt⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,?_⟩
  by_contra h
  apply hgt.not_ge
  apply hd (by positivity) (norm_nonneg _)
  exact (two_arrow_order hr v hL hN p (a/(2:ℝ)^J) hη).trans
    (add_le_add (le_of_not_ge h) le_rfl)

end
end SharpTour
