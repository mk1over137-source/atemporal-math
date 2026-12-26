/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import TrigapFactor

/-! # A product gap and its doubling estimate

Use the periodic energy sin²(πx), comparable from below to distance squared
on the circle. A product of squared cosines controls the total such energy
up to truncation at one. Its value at twice the frequency controls the
second moment of the energy without lifting the phase to the real line. -/

namespace Trigap
open Real Finset
noncomputable section

/-- Squared sine, of period one. -/
def energy (x : ℝ) : ℝ := 1 - factor x

theorem energy_nonneg (x : ℝ) : 0 ≤ energy x := sub_nonneg.mpr (factor_le _)

/-- Distance to the nearest integer. -/
def torus (x : ℝ) : ℝ := |x - round x|

theorem torus_energy (x : ℝ) : 4 * torus x ^ 2 ≤ energy x := by
  have ht := abs_sub_round x
  have hl : |π * (x - round x)| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith [mul_le_mul_of_nonneg_left ht pi_pos.le]
  have he := mul_abs_le_abs_sin hl
  rw [abs_mul,abs_of_pos pi_pos,←mul_assoc,div_mul_cancel₀ _ pi_pos.ne',
    mul_sub,mul_comm π (round x : ℝ),sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,
    one_zpow,one_mul] at he
  have hsq := pow_le_pow_left₀ (by positivity) he 2
  rw [sq_abs] at hsq
  unfold energy factor torus
  nlinarith [sin_sq_add_cos_sq (π*x)]

variable {ι : Type*}

/-- A product bound that also works when a factor vanishes. -/
private theorem linear_majorant (t : ι → ℝ) (s : Finset ι) :
    (∏ i ∈ s, factor (t i)) * (1 + ∑ i ∈ s, energy (t i)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hl := mul_le_mul_of_nonneg_left ih (factor_nonneg (t i))
    have hp : factor (t i) * ∏ j ∈ s, factor (t j) ≤ 1 :=
      (mul_le_of_le_one_right (factor_nonneg _) (prod_le_one₀
        (fun _ _ => factor_nonneg _) (fun _ _ => factor_le _))).trans (factor_le _)
    have hu := mul_le_mul_of_nonneg_right hp (energy_nonneg (t i))
    unfold energy at *
    linarith only [hl,hu]

variable [Fintype ι]

theorem product_gap (t : ι → ℝ) :
    min 1 (∑ i, energy (t i)) ≤ 2 * (1-product t) := by
  rcases le_total (product t) (1/2) with h|h
  · exact (min_le_left _ _).trans (by linarith)
  apply (min_le_right _ _).trans
  have hl : product t * (1 + ∑ i, energy (t i)) ≤ 1 := linear_majorant t _
  have hu := mul_le_mul_of_nonneg_right h
    (show 0 ≤ ∑ i, energy (t i) from sum_nonneg fun _ _ => energy_nonneg _)
  linarith only [hl,hu]

private theorem factor_double {x : ℝ} (hx : 1/2 ≤ factor x) :
    factor (2*x) ≤ factor x ^ 4 := by
  rw [factor,mul_left_comm,cos_two_mul]
  change (2 * factor x - 1)^2 ≤ _
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  exact pow_le_pow_left₀ (by linarith) (by nlinarith [sq_nonneg (1-factor x)]) 2

private theorem product_double_small {t : ι → ℝ} (h : 1/2 ≤ product t) :
    product (fun i => 2*t i) ≤ product t ^ 4 := by
  unfold product
  rw [← prod_pow]
  refine prod_le_prod₀ (fun i _ => factor_nonneg _) (fun i _ => factor_double ?_)
  have hi := delete t {i}
  rw [prod_singleton] at hi
  exact h.trans hi

/-- Doubling the argument bounds the fourth trigonometric moment. -/
theorem product_double (t : ι → ℝ) :
    3 - 4 * product t + product (fun i => 2*t i) ≤ 8 * (1 - product t)^2 := by
  rcases le_total (product t) (1/2) with h|h
  · nlinarith [product_le (fun i => 2*t i)]
  have h₀ := product_nonneg t
  have h₁ := product_le t
  have hl : 0 ≤ 5 - 2 * product t - product t ^2 := by nlinarith
  nlinarith only [product_double_small h, mul_nonneg (sq_nonneg (1-product t)) hl]

end
end Trigap
