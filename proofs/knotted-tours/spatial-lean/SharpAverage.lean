/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SharpStatement
import SharpDecay

/-! # Removing the conditioning on the initial vertex permutation -/

open Equiv Finset EightTrials CassonGauss ShuffleCS ExchangeMinor
open scoped BigOperators

namespace SharpTour
noncomputable section

variable {n r : ℕ} {C : Cross (Fin n)} (tie : Tie n) (u : ℝ)

/-- Probability of a particular value conditional on the initial tour. -/
def conditionalMass (C : Cross (Fin n)) (tie : Tie n) (u : ℝ) (ω : Perm (Fin n)) :=
  𝔼 y, if scoreTour le_rfl ω C tie y = u then (1:ℝ) else 0

theorem average_mass :
    (𝔼 x, if tourSum C tie x = u then (1:ℝ) else 0) = 𝔼 x, conditionalMass C tie u x := by
  unfold conditionalMass
  rw [expect_comm]
  have he (y : Experiment (3*(n/16)) (Fin (n/16))) :
      (𝔼 x, if scoreTour le_rfl x C tie y = u then (1:ℝ) else 0) =
      𝔼 x, if tourSum C tie x = u then (1:ℝ) else 0 :=
    Fintype.expect_equiv (reroute le_rfl y) _ _ (fun _ => rfl)
  simp only [he,Fintype.expect_const]

theorem average_bound (hr : 0 < r) (hn : 32*r ≤ n) (hw : Witnesses C)
    {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ ω, threshold r ≤ frequency C r ω → conditionalMass C tie u ω ≤ B / (n:ℝ)^2) :
    (𝔼 x, if tourSum C tie x = u then (1:ℝ) else 0) ≤
      B / (n:ℝ)^2 + Real.exp (-ExchangeMinor.rate r * n) := by
  classical
  rw [average_mass]
  refine le_trans ?_ (add_le_add le_rfl (sampled_minors hw hr hn))
  rw [BlockSampling.uniform, ← Fintype.expect_const (ι := Perm (Fin n)) (B / (n:ℝ)^2),
    ← expect_add_distrib]
  apply expect_le_expect
  intro ω _
  rw [Set.indicator_apply]
  split
  · rw [Pi.one_apply]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    apply expect_le univ_nonempty
    intro _ _
    split <;> simp
  · next h =>
      rw [add_zero]
      exact hf ω (le_of_not_gt h)

end
end SharpTour
