/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Uniform conversion of the exponential errors into inverse powers -/

namespace SharpTour
open Real
noncomputable section

/-- A uniform bound on x^k exp(-cx) for nonnegative x. -/
def expCost (c : ℝ) (k : ℕ) : ℝ := k.factorial / c^k

theorem exp_weight {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (k : ℕ) :
    exp (-c*x) * x^k ≤ expCost c k := by
  have he := pow_div_factorial_le_exp (c*x) (by positivity) k
  rw [mul_pow,div_le_iff₀ (by positivity)] at he
  rw [neg_mul,exp_neg,expCost,div_eq_inv_mul]
  field_simp
  linarith

theorem power_cutoff {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {L x : ℝ}, 0 < L → 0 ≤ x →
      x^64 ≤ 1/L^1024 + 2 * exp (-c*L) → x ≤ D/L^16 := by
  let D := 1 + 2 * expCost c 1024
  have hD : 1 ≤ D := le_add_of_nonneg_right (by unfold expCost; positivity)
  refine ⟨D,hD,?_⟩
  intro L x hL hx h
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : (64:ℕ) ≠ 0) (by linarith : 0 ≤ D)
  refine le_trans ?_ (le_self_pow₀ hD (by decide))
  rw [mul_pow,← pow_mul,show (16:ℕ) * 64 = 1024 by decide]
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L^1024)).trans
  rw [add_mul,div_mul_cancel₀ _ (by positivity),mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_weight hc hL.le _) (by norm_num))

end
end SharpTour
